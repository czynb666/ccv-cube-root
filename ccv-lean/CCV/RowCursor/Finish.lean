import CCV.RowCursor.Start
import CCV.TreeCursor.Twig

namespace CCV.RowCursor
open Registers IndexExpr Model Lift.Scalar TreeCursor

variable {v : Nat}

private def encodeOffset : Option Nat → Nat
  | none => 0
  | some d => d + 1

/-- Code zero is vacant. Positive codes select offsets 0, 5 or 10. -/
private def offsetCode (q tag : Expr v) : Expr v :=
  slotValue tag (.iteLt (q % 2) 1 1 0) (.iteLt (q % 2) 1 6 11)

private theorem eval_offsetCode (q tag : Expr v) (g : BGate) (z : Nat) (x : Bank v)
    (ht : tag.eval z x = (Encoding.encodeRow g).tag) :
    (offsetCode q tag).eval z x = encodeOffset (RowLayout.aliasOffset (q.eval z x) g) := by
  rw [offsetCode, eval_slotValue _ _ _ g _ _ ht]
  change (if g.isCmp then (if q.eval z x % 2 < 1 then 6 else 11)
    else if unaryRow g then (if q.eval z x % 2 < 1 then 1 else 0) else 0) = _
  by_cases h : q.eval z x % 2 = 0 <;> cases g <;>
    simp [Nat.lt_one_iff, h, BGate.isCmp, unaryRow, RowLayout.aliasOffset, encodeOffset]

private def atOffset (r code : Expr v) (s : Expr v → Term v) : Term v :=
  let d := code - 1
  .iteLt code 1 (.lit false) (.iteLt r d (.lit false) (s (r - d)))

private def atOffsetTree (r : Nat) (s : Nat → Words.Expr) : Option Nat → Words.Expr
  | none => .lit false
  | some d => if d ≤ r then s (r - d) else .lit false

private theorem eval_atOffset (r code : Expr v) (s : Expr v → Term v) (z : Nat) (x : Bank v)
    (off : Option Nat) (f : Nat → Words.Expr) (hc : code.eval z x = encodeOffset off)
    (hs : ∀ k, (s k).eval z x = f (k.eval z x)) :
    (atOffset r code s).eval z x = atOffsetTree (r.eval z x) f off := by
  simp only [atOffset, Term.eval, hs]
  change (if code.eval z x < 1 then Words.Expr.lit false else
    if r.eval z x < code.eval z x - 1 then .lit false else f (r.eval z x - (code.eval z x - 1))) = _
  rw [hc]
  cases off with
  | none => rfl
  | some d =>
    by_cases h : d ≤ r.eval z x
    · simp [encodeOffset, atOffsetTree, h, Nat.not_lt.mpr h]
    · simp [encodeOffset, atOffsetTree, h, Nat.lt_of_not_ge h]

private def previous (w n m t p q : Expr v) : Term v :=
  .var (Twig.offset w n m t + Rows.index n p q)

private theorem eval_previous (w n m t p q : Expr v) (z : Nat) (x : Bank v) :
    (previous w n m t p q).eval z x = RowLayout.prev (w.eval z x) (n.eval z x)
      (m.eval z x) (t.eval z x) (p.eval z x) (q.eval z x) := by
  change Words.Expr.var ((Twig.offset w n m t).eval z x + (Rows.index n p q).eval z x) = _
  rw [Twig.eval_offset, Rows.eval_index]
  rfl

private def directTree (w n m q r : Nat) : Words.Expr :=
  Encoding.atRow w n m (q / 2) fun g =>
    atOffsetTree r (RowLayout.start w n m (q / 2)) (RowLayout.aliasOffset q g)

private theorem finish_tree (w n m t p r : Nat) :
    Encoding.anyTree (2*n) (fun q => .and (RowLayout.prev w n m t p q) (directTree w n m q r)) =
      RowLayout.finish RowLayout.start w n m (RowLayout.prev w n m t) p r := by
  with_unfolding_all rfl

private def direct (w n m q r : Expr v) : Term v :=
  let i := q / 2
  atRow w n m i (atOffset r.wk.wk.wk (offsetCode q.wk.wk.wk (.var 0))
    (start w.wk.wk.wk n.wk.wk.wk m.wk.wk.wk i.wk.wk.wk))

private theorem eval_direct (w n m q r : Expr v) (z : Nat) (x : Bank v) :
    (direct w n m q r).eval z x = directTree (w.eval z x) (n.eval z x) (m.eval z x)
      (q.eval z x) (r.eval z x) := by
  rw [direct, eval_atRow, directTree]
  refine congrArg (Encoding.atRow _ _ _ (q.eval z x / 2)) (funext fun g => ?_)
  rw [eval_atOffset _ _ _ _ _ _ _ (eval_offsetCode _ _ g _ _ rfl)
    (fun k => eval_start _ _ _ _ k _ _)]
  simp only [Expr.eval_wk]
  rfl

def finish (w n m t p q : Expr v) : Term v :=
  .any (2*n) (.and (previous w.wk n.wk m.wk t.wk p.wk (.var 0))
    (direct w.wk n.wk m.wk (.var 0) q.wk))

theorem eval_finish (w n m t p q : Expr v) (z : Nat) (x : Bank v) :
    (finish w n m t p q).eval z x = RowLayout.finish RowLayout.start
      (w.eval z x) (n.eval z x) (m.eval z x)
      (RowLayout.prev (w.eval z x) (n.eval z x) (m.eval z x) (t.eval z x))
      (p.eval z x) (q.eval z x) := by
  simp only [finish, Term.eval_any, Term.eval, eval_previous, eval_direct, Expr.eval_wk]
  exact finish_tree (w.eval z x) (n.eval z x) (m.eval z x) (t.eval z x) (p.eval z x) (q.eval z x)

#print axioms eval_finish

end CCV.RowCursor
