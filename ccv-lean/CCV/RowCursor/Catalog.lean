import CCV.RowCursor.Term
import CCV.MuxCursor.Bit

namespace CCV.RowCursor
open Registers IndexExpr TreeCursor

variable {v r : Nat}

private def checkBit (base k i : Expr v) : Term v :=
  let a := Term.var (base + i)
  .iteLt (Twig.digit k i) 1 (.not a) a

private theorem eval_checkBit (base k i : Expr v) (z : Nat) (x : Bank v) :
    (checkBit base k i).eval z x =
      if (k.eval z x).testBit (i.eval z x) then .var (base.eval z x + i.eval z x)
      else .not (.var (base.eval z x + i.eval z x)) := by
  rw [checkBit, Term.eval, Twig.eval_digit, MuxCursor.Bit.digit_testBit]
  cases (k.eval z x).testBit (i.eval z x) <;> rfl

/-- The capped place still detects overflow without building a variable power. -/
def eqBits (base w k : Expr v) : Term v :=
  .iteLt k (Twig.place k w) (.all w (checkBit base.wk k.wk (.var 0))) (.lit false)

theorem eval_eqBits (base w k : Expr v) (z : Nat) (x : Bank v) :
    (eqBits base w k).eval z x = Encoding.eqBits (base.eval z x) (w.eval z x) (k.eval z x) := by
  have fit : k.eval z x < min (k.eval z x + 1) (2 ^ w.eval z x) ↔
      k.eval z x < 2 ^ w.eval z x := by omega
  rw [eqBits, Term.eval, Twig.eval_place, Term.eval_all, Encoding.eqBits, Encoding.eqWordConst]
  simp only [fit, eval_checkBit, Expr.eval_wk]
  with_unfolding_all rfl

def gateBank (g : Model.BGate) (x : Bank v) : Bank (v+3) :=
  let row := Encoding.encodeRow g
  push row.tag (push row.p (push row.q x))

private def supply (body : Term (v+3)) (tag p q : Expr r) (σ : Fin v → Expr r) : Term r :=
  body.subst (Fin.cases tag (Fin.cases p (Fin.cases q σ)))

private theorem eval_supply (body : Term (v+3)) (tag p q : Expr r) (σ : Fin v → Expr r)
    (z : Nat) (x : Bank r) :
    (supply body tag p q σ).eval z x = body.eval z
      (push (tag.eval z x) (push (p.eval z x) (push (q.eval z x) (fun j => (σ j).eval z x)))) := by
  rw [supply, Term.eval_subst]
  refine congrArg (fun y => body.eval z y) (funext fun j => ?_)
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases <;> rfl

/-- The two comparison inputs bind in the order p, q, but the body always
    receives tag, p, q at indices 0, 1, 2. -/
private def anyGate (n m : Expr v) (body : Term (v+3)) : Term v :=
  let fixed := fun tag p => supply body tag p 0 Expr.var
  let unary := fun len tag => Term.any len
    (supply body tag (.var 0) 0 (fun j => .var j.succ))
  let cmp := Term.any (2*n) (.any (2*n).wk
    (supply body 6 (.var 1) (.var 0) (fun j => .var j.succ.succ)))
  .or (.or (.or (fixed 0 0) (unary m 1)) (.or (fixed 2 0) (fixed 2 1)))
    (.or (.or (unary (2*n) 3) (unary (2*n) 4)) (.or (unary (2*n) 5) cmp))

private theorem eval_anyGate (n m : Expr v) (body : Term (v+3)) (z : Nat) (x : Bank v) :
    (anyGate n m body).eval z x = Encoding.anyGate (n.eval z x) (m.eval z x)
      (fun g => body.eval z (gateBank g x)) := by
  simp only [anyGate, Term.eval, Term.eval_any, eval_supply, Expr.eval_wk]
  rfl

private def isRow (w i tag p q : Expr v) : Term v :=
  let base := i * (3 + w + w)
  .and (eqBits base 3 tag) (.and (eqBits (base + 3) w p) (eqBits (base + 3 + w) w q))

private theorem eval_isRow (w i : Expr v) (z : Nat) (x : Bank v) (g : Model.BGate) :
    (isRow w.wk.wk.wk i.wk.wk.wk (.var 0) (.var 1) (.var 2)).eval z (gateBank g x) =
      Encoding.isRow (w.eval z x) (i.eval z x) g := by
  simp only [isRow, Term.eval, eval_eqBits, Expr.eval, Expr.eval_wk, Bin.eval]
  rfl

def atRow (w n m i : Expr v) (body : Term (v+3)) : Term v :=
  anyGate n m (.and (isRow w.wk.wk.wk i.wk.wk.wk (.var 0) (.var 1) (.var 2)) body)

theorem eval_atRow (w n m i : Expr v) (body : Term (v+3)) (z : Nat) (x : Bank v) :
    (atRow w n m i body).eval z x = Encoding.atRow (w.eval z x) (n.eval z x)
      (m.eval z x) (i.eval z x) (fun g => body.eval z (gateBank g x)) := by
  simp only [atRow, eval_anyGate, Term.eval, eval_isRow, Encoding.atRow]

#print axioms eval_eqBits
#print axioms eval_atRow

end CCV.RowCursor
