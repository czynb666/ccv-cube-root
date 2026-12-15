import CCV.RowCursor.AcceptPorts
import CCV.RowCursor.Catalog

namespace CCV.RowCursor
open Registers IndexExpr Model

variable {v : Nat}

/-- The nested binders put tag, p, q, and the earlier row number in slots 0..3. -/
private def earlier (w n m i : Expr v) (body : Term (v+4)) : Term v :=
  .any i (atRow w.wk n.wk m.wk (.var 0) body)

private theorem eval_earlier (w n m i : Expr v) (body : Term (v+4)) (z : Nat) (x : Bank v)
    (f : Nat → BGate → Bool)
    (h : ∀ j g, body.eval z (gateBank g (push j x)) = .lit (f j g)) :
    (earlier w n m i body).eval z x =
      Encoding.earlier (w.eval z x) (n.eval z x) (m.eval z x) (i.eval z x) f := by
  simp only [earlier, Term.eval_any, eval_atRow, Expr.eval_wk, h, Encoding.earlier]
  rfl

def available (w n m i p : Expr v) : Term v :=
  let target := p.wk.wk.wk.wk
  .and (earlier w n m i (produces (.var 3) (.var 0) target))
    (.not (earlier w n m i (refs (.var 0) (.var 1) (.var 2) target)))

theorem eval_available (w n m i p : Expr v) (z : Nat) (x : Bank v) :
    (available w n m i p).eval z x = Encoding.available (w.eval z x) (n.eval z x)
      (m.eval z x) (i.eval z x) (p.eval z x) := by
  simp only [available, Term.eval, Encoding.available]
  refine congr (congrArg Words.Expr.and ?_) (congrArg Words.Expr.not ?_)
  · apply eval_earlier
    intro j g
    rw [eval_produces _ _ _ g z _ rfl]
    simp only [Expr.eval_wk]
    rfl
  · apply eval_earlier
    intro j g
    rw [eval_refs _ _ _ _ g z _ rfl rfl rfl]
    simp only [Expr.eval_wk]
    rfl

def localTest (w n m i : Expr v) : Term (v+3) :=
  let check := available w.wk.wk.wk n.wk.wk.wk m.wk.wk.wk i.wk.wk.wk
  testRefs (.var 0) (.var 1) (.var 2) (check (.var 1)) (check (.var 2))

theorem eval_localTest (w n m i : Expr v) (g : BGate) (z : Nat) (x : Bank v) :
    (localTest w n m i).eval z (gateBank g x) =
      Encoding.localTest (w.eval z x) (n.eval z x) (m.eval z x) (i.eval z x) g := by
  unfold localTest Encoding.localTest
  apply eval_testRefs _ _ _ _ _ g _ z _ rfl rfl rfl <;>
    simp only [eval_available, Expr.eval_wk] <;> rfl

def rowTest (w n m i : Expr v) : Term v := atRow w n m i (localTest w n m i)

theorem eval_rowTest (w n m i : Expr v) (z : Nat) (x : Bank v) :
    (rowTest w n m i).eval z x =
      Encoding.rowTest (w.eval z x) (n.eval z x) (m.eval z x) (i.eval z x) := by
  simp only [rowTest, eval_atRow, eval_localTest, Encoding.rowTest]

def checkRows (w n m : Expr v) : Term v := .all n (rowTest w.wk n.wk m.wk (.var 0))

theorem eval_checkRows (w n m : Expr v) (z : Nat) (x : Bank v) :
    (checkRows w n m).eval z x = Encoding.checkRows (w.eval z x) (n.eval z x) (m.eval z x) := by
  simp only [checkRows, Term.eval_all, eval_rowTest, Expr.eval_wk, Encoding.checkRows]
  rfl

/-- The counter reads just the three tag bits, not the full row selector. -/
def cmpBit (w i : Expr v) : Term v := eqBits (i * (3 + w + w)) 3 6

theorem eval_cmpBit (w i : Expr v) (z : Nat) (x : Bank v) :
    (cmpBit w i).eval z x = Encoding.cmpBit (w.eval z x) (i.eval z x) := by
  rw [cmpBit, eval_eqBits]
  rfl

#print axioms eval_available
#print axioms eval_localTest
#print axioms eval_rowTest
#print axioms eval_checkRows
#print axioms eval_cmpBit

end CCV.RowCursor
