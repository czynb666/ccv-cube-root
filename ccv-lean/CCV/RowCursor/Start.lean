import CCV.RowCursor.Catalog
import CCV.RowCursor.Counter

namespace CCV.RowCursor
open Registers IndexExpr Model Lift.Scalar

variable {v : Nat}

/-- Dispatch shared by the occupancy bit and the destination row offset.
    Only tags 1, 2, 5 and 6 allocate rows. -/
def slotValue (tag unary cmp : Expr v) : Expr v :=
  .iteLt tag 1 0 (.iteLt tag 3 unary (.iteLt tag 5 0 (.iteLt tag 6 unary cmp)))

theorem eval_slotValue (tag unary cmp : Expr v) (g : BGate) (z : Nat) (x : Bank v)
    (ht : tag.eval z x = (Encoding.encodeRow g).tag) :
    (slotValue tag unary cmp).eval z x =
      if g.isCmp then cmp.eval z x else if unaryRow g then unary.eval z x else 0 := by
  simp only [slotValue, Expr.eval, ht]
  cases g <;> rfl

private def occupied (w n m j : Expr v) : Term v :=
  let first : Expr v := .iteLt (j % 11) 1 1 0
  atRow w n m (j / 11) (.iteLt (slotValue (.var 0) first.wk.wk.wk 1) 1 (.lit false) (.lit true))

private def occupiedTree (w n m j : Nat) : Words.Expr :=
  Encoding.atRow w n m (j / 11) fun g => .lit (g.isCmp || (decide (j % 11 = 0) && unaryRow g))

private theorem eval_occupied (w n m j : Expr v) (z : Nat) (x : Bank v) :
    (occupied w n m j).eval z x =
      occupiedTree (w.eval z x) (n.eval z x) (m.eval z x) (j.eval z x) := by
  rw [occupied, eval_atRow, occupiedTree]
  refine congrArg (Encoding.atRow _ _ _ (j.eval z x / 11)) (funext fun g => ?_)
  rw [Term.eval, eval_slotValue _ _ _ g _ _ rfl]
  simp only [Expr.eval_wk]
  change (if (if g.isCmp then 1 else if unaryRow g then
    (if j.eval z x % 11 < 1 then 1 else 0) else 0) < 1 then Words.Expr.lit false else .lit true) = _
  by_cases h : j.eval z x % 11 = 0 <;> simp [Nat.lt_one_iff, h] <;>
    cases g.isCmp <;> cases unaryRow g <;> rfl

private def threshold (w n m i k : Nat) : Words.Expr :=
  Encoding.Counter.fits (Encoding.height w n m + 3) (11*i) k (occupiedTree w n m)

private theorem start_tree (w n m i k : Nat) :
    (if k < 1 then threshold w n m i 0 else
      Words.Expr.and (threshold w n m i k) (.not (threshold w n m i (k-1)))) =
      RowLayout.start w n m i k := by
  cases k <;> with_unfolding_all rfl

private def startLE (w n m i k : Expr v) : Term v :=
  fits w n m 3 (11*i) k (occupied w.wk n.wk m.wk (.var 0))

private theorem eval_startLE (w n m i k : Expr v) (z : Nat) (x : Bank v) :
    (startLE w n m i k).eval z x = threshold (w.eval z x) (n.eval z x) (m.eval z x)
      (i.eval z x) (k.eval z x) := by
  simp only [startLE, eval_fits, eval_occupied, Expr.eval_wk]
  rfl

/-- At zero the threshold alone is the entire tree. -/
def start (w n m i k : Expr v) : Term v :=
  .iteLt k 1 (startLE w n m i 0)
    (.and (startLE w n m i k) (.not (startLE w n m i (k-1))))

theorem eval_start (w n m i k : Expr v) (z : Nat) (x : Bank v) :
    (start w n m i k).eval z x = RowLayout.start (w.eval z x) (n.eval z x) (m.eval z x)
      (i.eval z x) (k.eval z x) := by
  simp only [start, Term.eval, eval_startLE]
  exact start_tree (w.eval z x) (n.eval z x) (m.eval z x) (i.eval z x) (k.eval z x)

#print axioms eval_start

end CCV.RowCursor
