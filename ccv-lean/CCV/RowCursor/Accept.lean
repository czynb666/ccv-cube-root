import CCV.RowCursor.AcceptRows
import CCV.RowCursor.Counter

namespace CCV.RowCursor
open Registers IndexExpr

variable {v : Nat}

def limitTest (w n m cap : Expr v) : Term v :=
  fits w n m 0 n cap (cmpBit w.wk (.var 0))

theorem eval_limitTest (w n m cap : Expr v) (z : Nat) (x : Bank v) :
    (limitTest w n m cap).eval z x =
      Encoding.limitTest (w.eval z x) (n.eval z x) (m.eval z x) (cap.eval z x) := by
  simp only [limitTest, eval_fits, eval_cmpBit, Expr.eval_wk, Encoding.limitTest]
  rfl

def accept (w n m cap : Expr v) : Term v :=
  .and (checkRows w n m) (limitTest w n m cap)

theorem eval_accept (w n m cap : Expr v) (z : Nat) (x : Bank v) :
    (accept w n m cap).eval z x =
      Encoding.accept (w.eval z x) (n.eval z x) (m.eval z x) (cap.eval z x) := by
  rw [accept, Term.eval, eval_checkRows, eval_limitTest, Encoding.accept]

#print axioms eval_limitTest
#print axioms eval_accept

end CCV.RowCursor
