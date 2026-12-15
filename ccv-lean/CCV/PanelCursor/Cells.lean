import CCV.PanelCursor.Base

namespace CCV.PanelCursor
open Registers IndexExpr RowCursor
variable {v : Nat}

/-- At zero records both layers consist of single-gate cells. -/
def emptyCell (N i j : Expr v) : Term v :=
  .iteLt i 2 (.iteLt j 1 (.lit true) (.lit false)) <|
  .iteLt i 3 (.iteLt N 3 (.lit false) (.lit true)) (.lit false)

theorem eval_emptyCell (N i j : Expr v) (z : Nat) (x : Bank v) :
    (emptyCell N i j).eval z x = .lit (if i.eval z x = 2 then decide (3 ≤ N.eval z x)
      else decide (i.eval z x < 2 ∧ j.eval z x = 0)) := by
  change (if i.eval z x < 2 then
      if j.eval z x < 1 then Words.Expr.lit true else .lit false
    else if i.eval z x < 3 then
      if N.eval z x < 3 then .lit false else .lit true
    else .lit false) = _
  rcases Nat.lt_trichotomy (i.eval z x) 2 with h | h | h
  · by_cases hj : j.eval z x = 0 <;> simp [h, Nat.ne_of_lt h, Nat.lt_one_iff, hj]
  · by_cases hn : 3 ≤ N.eval z x
    · simp [h, hn, Nat.not_lt.mpr hn]
    · simp [h, hn, Nat.lt_of_not_ge hn]
  · simp [Nat.ne_of_gt h, Nat.not_lt.mpr (Nat.le_of_lt h),
      Nat.not_lt.mpr (show 3 ≤ i.eval z x from h)]

def compose (m n N t p q : Expr v) : Term v :=
  .any (2*n) (.and (prev m.wk n.wk N.wk t.wk p.wk (.var 0))
    (prev m.wk n.wk N.wk t.wk (.var 0) q.wk))

theorem eval_compose (m n N t p q : Expr v) (z : Nat) (x : Bank v) :
    (compose m n N t p q).eval z x = RowLayout.compose (2*n.eval z x)
      (MixedInput.prev (m.eval z x) (n.eval z x) (N.eval z x) (t.eval z x))
      (p.eval z x) (q.eval z x) := by
  simp only [compose, Term.eval_any, Term.eval, eval_prev, Expr.eval_wk]
  rfl

def choices (n i : Expr v) : Expr v :=
  .iteLt i (2*n) (17*n) (.iteLt i (3*n+1) (n+1) (17*n+1))

theorem eval_choices (n i : Expr v) (z : Nat) (x : Bank v) :
    (choices n i).eval z x = MixedInput.choices (n.eval z x) (i.eval z x) := by
  change (if i.eval z x < 2*n.eval z x then 17*n.eval z x else
    if i.eval z x < 3*n.eval z x + 1 then n.eval z x + 1 else 17*n.eval z x + 1) = _
  simp only [Nat.lt_succ_iff, MixedInput.choices]

def column (n i k : Expr v) : Expr v := .iteLt i (2*n) (k+3) k

theorem eval_column (n i k : Expr v) (z : Nat) (x : Bank v) :
    (column n i k).eval z x = MixedInput.col (n.eval z x) (i.eval z x) (k.eval z x) := rfl

/-- The digit is a literal in the source expression, not an extra subcircuit. -/
def digit (k j : Expr v) : Term v :=
  .iteLt (TreeCursor.Twig.digit k j) 1 (.lit false) (.lit true)

theorem eval_digit (k j : Expr v) (z : Nat) (x : Bank v) :
    (digit k j).eval z x = .lit (Encoding.Extra.digit (k.eval z x) (j.eval z x)) := by
  rw [digit, Term.eval, TreeCursor.Twig.eval_digit]
  cases Encoding.Extra.digit (k.eval z x) (j.eval z x) <;> rfl

#print axioms eval_emptyCell
#print axioms eval_compose
#print axioms eval_digit
end CCV.PanelCursor
