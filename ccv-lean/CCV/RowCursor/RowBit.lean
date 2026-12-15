import CCV.RowCursor.RowInspect
import CCV.RowCursor.Start

namespace CCV.RowCursor
open Registers IndexExpr

variable {v : Nat}

private def rowCandidate (w n m t p q j k : Expr v) : Term v :=
  atRow w n m j (inspect w.wk.wk.wk n.wk.wk.wk m.wk.wk.wk t.wk.wk.wk
    k.wk.wk.wk p.wk.wk.wk q.wk.wk.wk (.var 0) (.var 1) (.var 2))

private theorem eval_rowCandidate (w n m t p q j k : Expr v) (z : Nat) (x : Bank v) :
    (rowCandidate w n m t p q j k).eval z x =
      Encoding.atRow (w.eval z x) (n.eval z x) (m.eval z x) (j.eval z x)
        (RowLayout.Rows.inspect (w.eval z x) (n.eval z x)
          (RowLayout.prev (w.eval z x) (n.eval z x) (m.eval z x) (t.eval z x)) (k.eval z x)
          (observeRow (k.eval z x) (p.eval z x) (11*n.eval z x) (q.eval z x))) := by
  rw [rowCandidate, eval_atRow]
  refine congrArg (Encoding.atRow _ _ _ _) (funext fun g => ?_)
  rw [eval_inspect _ _ _ _ _ _ _ _ _ _ g _ _ rfl rfl rfl]
  simp only [Expr.eval_wk]
  rfl

private def padRow (n p q k : Expr v) : Term v :=
  .iteLt p k (.lit false) (RowPattern.query (11*n) q (.src false))

private theorem eval_padRow (n p q k : Expr v) (z : Nat) (x : Bank v) :
    (padRow n p q k).eval z x = .lit (decide (k.eval z x ≤ p.eval z x) &&
      RowLayout.rowQuery (11*n.eval z x) (q.eval z x) .minus) := by
  rw [padRow, Term.eval, RowPattern.eval_query]
  split
  · rw [decide_eq_false (by omega)]; rfl
  · rw [decide_eq_true (by omega)]; rfl

/-- The record mask binds `k,j` and the padding mask binds only `k`.
    Neither the terminal lookup nor the empty folds are elided. -/
def rowBit (w n m t p q : Expr v) : Term v :=
  let record := start w.wk.wk n.wk.wk m.wk.wk (.var 1) (.var 0)
  let last := start w.wk n.wk m.wk n.wk (.var 0)
  let entries := Term.any n (.any (11*n).wk (.and record
    (rowCandidate w.wk.wk n.wk.wk m.wk.wk t.wk.wk p.wk.wk q.wk.wk (.var 1) (.var 0))))
  let padding := Term.any (11*n) (.and last (padRow n.wk p.wk q.wk (.var 0)))
  .or entries padding

theorem eval_rowBit (w n m t p q : Expr v) (z : Nat) (x : Bank v) :
    (rowBit w n m t p q).eval z x =
      RowLayout.rowBit RowLayout.start (w.eval z x) (n.eval z x) (m.eval z x)
        (RowLayout.prev (w.eval z x) (n.eval z x) (m.eval z x) (t.eval z x)) (p.eval z x)
        (RowLayout.rowQuery (11*n.eval z x) (q.eval z x)) := by
  simp only [rowBit, Term.eval, Term.eval_any, eval_start, eval_rowCandidate, eval_padRow, Expr.eval_wk]
  with_unfolding_all rfl

#print axioms eval_rowBit

end CCV.RowCursor
