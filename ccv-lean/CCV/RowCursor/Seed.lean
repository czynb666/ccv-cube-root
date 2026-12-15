import CCV.RowCursor.Catalog

namespace CCV.RowCursor
open Registers IndexExpr

variable {v : Nat}

private def seedEq (a b : Expr v) : Term v :=
  .iteLt a b (.lit false) (.iteLt b a (.lit false) (.lit true))

private theorem eval_seedEq (a b : Expr v) (z : Nat) (x : Bank v) :
    (seedEq a b).eval z x = .lit (decide (a.eval z x = b.eval z x)) := by
  simp only [seedEq, Term.eval]
  split
  · rw [decide_eq_false (by omega)]
  split
  · rw [decide_eq_false (by omega)]
  · rw [decide_eq_true (by omega)]

/-- Only the even output of tag 4 follows an earlier port. -/
private def seedRef (p tag a : Expr v) : Expr v :=
  .iteLt tag 4 p (.iteLt tag 5 (.iteLt (p % 2) 1 a p) p)

private theorem eval_seedRef (p tag a : Expr v) (g : Model.BGate) (z : Nat) (x : Bank v)
    (ht : tag.eval z x = (Encoding.encodeRow g).tag)
    (ha : a.eval z x = (Encoding.encodeRow g).p) :
    (seedRef p tag a).eval z x = (RowLayout.copyRef (p.eval z x) g).getD (p.eval z x) := by
  change (if tag.eval z x < 4 then p.eval z x else if tag.eval z x < 5 then
    (if p.eval z x % 2 < 1 then a.eval z x else p.eval z x) else p.eval z x) = _
  rw [ht, ha]
  cases g <;> simp [Encoding.encodeRow, RowLayout.copyRef, Nat.lt_one_iff]
  split <;> rfl

def seed (w n m p q : Expr v) : Term v :=
  atRow w n m (p / 2) (seedEq (seedRef p.wk.wk.wk (.var 0) (.var 1)) q.wk.wk.wk)

theorem eval_seed (w n m p q : Expr v) (z : Nat) (x : Bank v) :
    (seed w n m p q).eval z x = RowLayout.seed (w.eval z x) (n.eval z x) (m.eval z x)
      (p.eval z x) (q.eval z x) := by
  rw [seed, eval_atRow, RowLayout.seed]
  refine congrArg (Encoding.atRow _ _ _ (p.eval z x / 2)) (funext fun g => ?_)
  rw [eval_seedEq, eval_seedRef _ _ _ g _ _ rfl rfl]
  simp only [Expr.eval_wk]
  rfl

#print axioms eval_seed

end CCV.RowCursor
