import CCV.ProbeCursor.FieldsWord
import CCV.MixedDigits.Dictionary
import CCV.PanelCursor.Base
import CCV.SeedCursor.Header

namespace CCV.ProbeCursor.Short
open IndexExpr Registers RowCursor
open TransCursor (get up eval_get eval_up eval_shift)
open MixedDigits.Dictionary (encodeOp)

variable {v : Nat}

private def address (m P N row col : Expr v) : Expr v :=
  PanelCursor.inputs m P N + (row * PanelCursor.pitch P + col)

private theorem eval_address (m P N row col : Expr v) (z : Nat) (d : Bank v) :
    (address m P N row col).eval z d = MixedProbe.addr (m.eval z d) (P.eval z d)
      (N.eval z d) (row.eval z d) (col.eval z d) := rfl

private def fork (a : Expr v) (yes no : Term v) : Term v :=
  .or (.and (.var a) yes) (.and (.not (.var a)) no)

private theorem eval_fork (a : Expr v) (yes no : Term v) (z : Nat) (d : Bank v) :
    (fork a yes no).eval z d =
      bitTree (a.eval z d) (fun c => if c then yes.eval z d else no.eval z d) := rfl

private def flag (a : Expr v) (body : Term (v+1)) : Term v :=
  fork a (get body 1) (get body 0)

private theorem eval_flag (a : Expr v) (body : Term (v+1)) (z : Nat) (d : Bank v) :
    (flag a body).eval z d = bitTree (a.eval z d) (fun c => body.eval z (push c.toNat d)) := by
  rw [flag, eval_fork, eval_get, eval_get]
  rfl

private def number (m P N row : Expr v) (offset : Nat) (body : Term (v+1)) : Term v :=
  let b := 17*P+1
  word (b.log + 1) (SeedCursor.Header.span b)
    (address m.wk P.wk N.wk row.wk (.var 0 + .lit offset)) body

private theorem eval_number (m P N row : Expr v) (offset : Nat) (body : Term (v+1))
    (z : Nat) (d : Bank v) :
    (number m P N row offset body).eval z d =
      wordTree (fun i => MixedProbe.addr (m.eval z d) (P.eval z d) (N.eval z d)
        (row.eval z d) (i+offset)) (MixedInput.numBits (P.eval z d))
        (fun k => body.eval z (push k d)) := by
  rw [number, eval_word _ _ _ _ _ _ (SeedCursor.Header.eval_span (17*P+1) z d)]
  simp only [eval_address, eval_shift]
  rfl

-- An absent port skips the word altogether. With a present port, replace
-- the freshly bound value by its successor without retaining the raw copy.
private def operand (m P N r u : Expr v) (body : Term (v+1)) : Term v :=
  let row := 8*P+5+(2*r+u)
  fork (address m P N row 1) (number m P N row 4 (get (up body) (.var 0 + 1))) (get body 0)

private theorem eval_operand (m P N r u : Expr v) (body : Term (v+1)) (z : Nat) (d : Bank v) :
    (operand m P N r u body).eval z d =
      opTree (m.eval z d) (P.eval z d) (N.eval z d) (r.eval z d) (u.eval z d)
        (fun p => body.eval z (push (encodeOp p) d)) := by
  simp only [operand, eval_fork, eval_number, eval_get, eval_up]
  rfl

def panel (m P N r : Expr v) (body : Term (v+4)) : Term v :=
  let row := 4*P+3+(3*P+1+r)
  flag (address m P N (8*P+5+2*r) 2) <|
    number m.wk P.wk N.wk row.wk 0 <|
      operand m.wk.wk P.wk.wk N.wk.wk r.wk.wk 0 <|
        operand m.wk.wk.wk P.wk.wk.wk N.wk.wk.wk r.wk.wk.wk 1 body

theorem eval_panel (m P N r : Expr v) (body : Term (v+4)) (z : Nat) (d : Bank v) :
    (panel m P N r body).eval z d =
      MixedProbe.fields (m.eval z d) (P.eval z d) (N.eval z d) (r.eval z d) fun c start l u =>
        body.eval z (push (encodeOp u) (push (encodeOp l) (push start (push c.toNat d)))) := by
  simp only [panel, eval_flag, eval_number, eval_operand, eval_shift, panel_eq]
  rfl

#print axioms eval_panel

end CCV.ProbeCursor.Short
