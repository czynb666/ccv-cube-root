import CCV.ProbeCursor.PanelPath
import CCV.ProbeCursor.Key
import CCV.MixedInvRoute.Decision

namespace CCV.ProbeCursor.Target
open IndexExpr BuildCursor

set_option autoImplicit false

def flag (m P k r _j w : E) :=
  Head.select (PanelCursor.span m P (k+1)) w fun _ _ _ _ _ _ _ q =>
    PanelPath.select m P (k+1) r q fun _ _ _ _ => 0

def read (m P k r j w : E) :=
  Head.select (PanelCursor.span m P (k+1)) w fun tag p q a b s t v =>
    PanelPath.select m P (k+1) r v (virtual m P k j tag p q a b s t)

variable {z i : Nat}

private theorem span_eq (m P k : E) : val z i (PanelCursor.span m P (k+1)) =
    2 ^ Encoding.Extra.Mixed.size (val z i m) (val z i P) (val z i k+1) :=
  PanelCursor.eval_span m P (k+1) z (arg i)

theorem flag_ok (m P k : E) (target : Nat) (r j w : E) (R : Fin (val z i P)) (J : Fin 17)
    (hr : val z i r = R.val) (_hj : val z i j = J.val) :
    Targets z i (MixedInput.inputs (val z i m) (val z i P) (val z i k+1)) w (flag m P k r j w)
      (MixedProbe.localBit (val z i m) (0 : Fin (val z i k+1)) 0 (MixedInvRoute.hit target) R J) := by
  unfold flag MixedProbe.localBit
  apply Head.select_ok (span_eq (z := z) (i := i) m P k) R 0 0
  intro tag p q a b s t v
  rw [← hr]
  apply PanelPath.select_ok
  intros
  trivial

theorem read_ok (m P k : E) (X Y : Fin (val z i k+1)) (r j w : E) (R : Fin (val z i P)) (J : Fin 17)
    (hr : val z i r = R.val) (hj : val z i j = J.val) :
    Targets z i (MixedInput.inputs (val z i m) (val z i P) (val z i k+1)) w (read m P k r j w)
      (MixedDigits.Dictionary.source (val z i m) X Y R J) := by
  unfold read MixedDigits.Dictionary.source
  apply Head.select_ok (span_eq (z := z) (i := i) m P k) R X Y
  intro tag p q a b s t v
  rw [← hr, ← hj]
  apply PanelPath.select_ok
  intro c start l u C L U hc hl hu _
  apply Or.inr
  exact (eval_virtual m P k j tag p q a b s t c start l u z (arg i) C L U hc hl hu).symm

#print axioms flag_ok
#print axioms read_ok
end CCV.ProbeCursor.Target
