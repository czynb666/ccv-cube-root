import CCV.PanelCursor.Syntax
import CCV.PanelCursor.Kinds
import CCV.PanelCursor.Address
import CCV.PanelCursor.Lines
import CCV.PanelCursor.Cells

namespace CCV.PanelCursor
open Registers IndexExpr Encoding.Extra
open RowCursor (Term)
variable {v : Nat}

def shapeTest (m n N : Expr v) : Term v :=
  .and (syntaxTest m n N) (allFin n (lineRow m.wk n.wk N.wk (.var 0)))

theorem eval_shapeTest (m n N : Expr v) (z : Nat) (x : Bank v) :
    (shapeTest m n N).eval z x = Mixed.shapeTest (m.eval z x) (n.eval z x) (N.eval z x) := by
  simp only [shapeTest, Term.eval, eval_syntaxTest, eval_allFin, eval_lineRow, Expr.eval_wk]
  rfl

def accept (m n N t : Expr v) : Term v :=
  .and (isolate m n N (shapeTest m n N)) (slotsTest m n N t)

theorem eval_accept (m n N t : Expr v) (z : Nat) (x : Bank v) :
    (accept m n N t).eval z x = MixedInput.accept (m.eval z x) (n.eval z x) (N.eval z x)
      (MixedInput.prev (m.eval z x) (n.eval z x) (N.eval z x) (t.eval z x)) := by
  rw [accept, Term.eval, eval_isolate, eval_shapeTest, eval_slotsTest, MixedInput.accept]

def port (m n N t p j : Expr v) : Term v :=
  let b := kindBit m n N t p .bit
  let a := kindBit m n N t p .plane
  .iteLt j 1 b <| .iteLt j 2 a <| .iteLt j 3 (.or b a) (address m n N t p (j-3))

theorem eval_port (m n N t p j : Expr v) (z : Nat) (x : Bank v) :
    (port m n N t p j).eval z x = MixedInput.port (m.eval z x) (n.eval z x) (N.eval z x)
      (MixedInput.prev (m.eval z x) (n.eval z x) (N.eval z x) (t.eval z x))
      (p.eval z x) (j.eval z x) := by
  simp only [port, Term.eval, eval_kindBit, eval_address,
    show (j-3).eval z x = j.eval z x - 3 from rfl]
  rcases j.eval z x with _ | _ | _ | k <;> rfl

/-- The prefix counters only read the tape. The port and acceptance trees also
    contain references into the previous layer and cannot be clipped as a whole. -/
def display (m n N t i j : Expr v) : Term v :=
  .iteLt i (2*n) (port m n N t i j) <|
  .iteLt i (3*n+1) (isolate m n N (paid m n N (i-2*n) j)) <|
  .iteLt i (4*n+1+1) (isolate m n N (start m n N (i-(3*n+1)) j)) (accept m n N t)

theorem eval_display (m n N t i j : Expr v) (z : Nat) (x : Bank v) :
    (display m n N t i j).eval z x = MixedInput.display (m.eval z x) (n.eval z x) (N.eval z x)
      (MixedInput.prev (m.eval z x) (n.eval z x) (N.eval z x) (t.eval z x))
      (i.eval z x) (j.eval z x) := by
  simp only [display, Term.eval, eval_port, eval_isolate, eval_paid, eval_start, eval_accept,
    show (3*n+1).eval z x = 3*n.eval z x + 1 from rfl,
    show (4*n+1+1).eval z x = 4*n.eval z x + 1 + 1 from rfl, Nat.lt_succ_iff]
  rfl

def digits (m n N t i j : Expr v) : Term v :=
  .any (choices n i) (.and
    (display m.wk n.wk N.wk t.wk i.wk (column n.wk i.wk (.var 0))) (digit (.var 0) j.wk))

theorem eval_digits (m n N t i j : Expr v) (z : Nat) (x : Bank v) :
    (digits m n N t i j).eval z x = MixedInput.digits (m.eval z x) (n.eval z x) (N.eval z x)
      (MixedInput.prev (m.eval z x) (n.eval z x) (N.eval z x) (t.eval z x))
      (i.eval z x) (j.eval z x) := by
  simp only [digits, Term.eval_any, Term.eval, eval_choices, eval_display, eval_digit,
    eval_column, Expr.eval_wk]
  rfl

#print axioms eval_shapeTest
#print axioms eval_display
#print axioms eval_digits
end CCV.PanelCursor
