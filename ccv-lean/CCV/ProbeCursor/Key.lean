import CCV.MixedDigits.UnaryMachine
import CCV.MixedDigits.Select
import CCV.PanelCursor.Base

namespace CCV.ProbeCursor
open IndexExpr Registers MixedDigits.UnaryRow MixedDigits.Dictionary

set_option autoImplicit false

variable {v : Nat}

def spanE (m P N : Expr v) := PanelCursor.inputs m P N + PanelCursor.width P

theorem eval_spanE (m P N : Expr v) (z : Nat) (d : Bank v) :
    (spanE m P N).eval z d = MixedProbe.span (m.eval z d) (P.eval z d) (N.eval z d) := rfl

def boundE (m P k : Expr v) := spanE m P (k+1) + (radixE m P k).powC 12

theorem eval_boundE (m P k : Expr v) (z : Nat) (d : Bank v) :
    (boundE m P k).eval z d = bound (m.eval z d) (P.eval z d) (k.eval z d+1) := by
  change (spanE m P (k+1)).eval z d + ((radixE m P k).powC 12).eval z d = _
  rw [eval_spanE, Expr.eval_powC, eval_radixE]; rfl

private def packE (R : Expr v) (xs : List (Expr v)) := xs.foldr (fun a w => a + R*w) 0

private theorem eval_packE (R : Expr v) (xs : List (Expr v)) (z : Nat) (d : Bank v) :
    (packE R xs).eval z d = pack (R.eval z d) (xs.map (Expr.eval z d)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change a.eval z d + R.eval z d * (packE R xs).eval z d = _
    rw [ih]; rfl

/-- The final two digits distinguish an absent operand from parent zero. -/
def virtual (m P k j tag p q a b s t c start l u : Expr v) :=
  spanE m P (k+1) + packE (radixE m P k) [j, tag, p, q, a, b, s, t, c, start, l, u]

theorem eval_virtual (m P k j tag p q a b s t c start l u : Expr v)
    (z : Nat) (d : Bank v) (C : Bool) (L U : Option Nat)
    (hc : c.eval z d = C.toNat) (hl : l.eval z d = encodeOp L) (hu : u.eval z d = encodeOp U) :
    (virtual m P k j tag p q a b s t c start l u).eval z d =
      MixedProbe.span (m.eval z d) (P.eval z d) (k.eval z d+1) +
      key (k := k.eval z d) (radix (m.eval z d) (P.eval z d) (k.eval z d+1)) (j.eval z d)
        ⟨tag.eval z d, p.eval z d, q.eval z d, a.eval z d, b.eval z d, fun _ => 0⟩
        (s.eval z d) (t.eval z d) C (start.eval z d) L U := by
  change (spanE m P (k+1)).eval z d +
    (packE (radixE m P k) [j, tag, p, q, a, b, s, t, c, start, l, u]).eval z d = _
  rw [eval_spanE, eval_packE, eval_radixE]
  simp only [List.map_cons, List.map_nil, hc, hl, hu]
  rfl

#print axioms eval_boundE
#print axioms eval_virtual
end CCV.ProbeCursor
