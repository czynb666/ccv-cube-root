import CCV.ProbeCursor.Split
import CCV.MixedProbe.Read
import CCV.BuildCursor.Core

namespace CCV.ProbeCursor
open IndexExpr TreeCursor BuildCursor Encoding.Extra.Mixed

set_option autoImplicit false

/-- The symbolic terminal is relevant only outside the identity prefix. -/
def Targets (z i raw : Nat) (w pin : E) (e : Words.Expr) :=
  Along (fun t => t < raw ∨ t = val z i pin) (val z i w) e

namespace Head

private theorem rev_step (n w : Nat) :
    Trail.reverse (n+1) w = w%2 * 2^n + Trail.reverse n (w/2) := by
  unfold Trail.reverse
  rw [sum_head, Nat.pow_zero, Nat.div_one, Nat.add_sub_cancel, Nat.sub_zero]
  refine congrArg (_ + ·) (sum_congr fun i _ => ?_)
  rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, show n-(i+1) = n-1-i by omega]

private theorem power {R : Nat → Prop} (k w : Nat) (f : Nat → Words.Expr)
    (hf : Along R (w / 2^k) (f (Trail.reverse k w))) :
    Along R w (Fold.tree false (2^k) f) := by
  induction k generalizing w f with
  | zero => rw [Nat.pow_zero, Fold.tree_one]; simpa [Trail.reverse, total] using hf
  | succ k ih =>
    rw [rev_step, Nat.pow_succ', ← Nat.div_div_eq_div_mul] at hf
    have h := Nat.two_pow_pos k
    rw [Nat.pow_succ', Fold.tree_split _ _ (by omega), show 2*2^k/2 = 2^k by omega,
      show 2*2^k-2^k = 2^k by omega, ite_eq_right (by decide), Along]
    split
    next he =>
      rw [he, Nat.zero_mul, Nat.zero_add] at hf
      exact ih _ _ hf
    next he =>
      rw [show w%2 = 1 by omega, Nat.one_mul] at hf
      exact ih _ _ hf

private theorem guard {m P N j : Nat} (hj : j < (N+5)*P) (a w : Nat)
    {R : Nat → Prop} (hr : ∀ t, t < MixedInput.inputs m P N → R t) :
    Along R w (fieldEq m (size m P N) j a) := by
  rw [fieldEq, Encoding.eqBits, Encoding.eqWordConst]
  split
  · apply Split.along true (Nat.le_of_lt Nat.lt_log2_self)
    intro hi
    have hu := hr _ (Encoding.Extra.field_bound hj hi)
    generalize Split.skip _ _ _ = u at hu ⊢
    change Along _ _ (if a.testBit u then .var _ else .not (.var _))
    split <;> exact hu
  · trivial

variable {z i m P N j : Nat} {s : E}

def take (s w : E) (f : E → E → E) := f (Trail.reverseE s w) (w / s / 2)

private theorem take_ok (hs : val z i s = 2^size m P N) (hj : j < (N+5)*P)
    {w : E} {f : E → E → E} {F : Nat → Words.Expr}
    (hf : ∀ a p, Targets z i (MixedInput.inputs m P N) p (f a p) (F (val z i a))) :
    Targets z i (MixedInput.inputs m P N) w (take s w f) (mux m (size m P N) j F) := by
  apply power (size m P N) (val z i w) (fun a => .and (fieldEq m (size m P N) j a) (F a))
  rw [Along]
  split
  · exact guard hj _ _ (fun _ h => Or.inl h)
  · have hp := hf (Trail.reverseE s w) (w/s/2)
    unfold Targets at hp
    rw [show val z i (w/s/2) = val z i w / 2^size m P N / 2 from
      congrArg (fun n => val z i w / n / 2) hs,
      show val z i (Trail.reverseE s w) = Trail.reverse (size m P N) (val z i w) from
        Trail.eval_reverseE _ _ _ _ hs] at hp
    exact hp

abbrev Body := E → E → E → E → E → E → E → E → E

def select (s w : E) (f : Body) :=
  take s w fun tag w => take s w fun p w => take s w fun q w =>
  take s w fun a w => take s w fun b w => take s w fun x w => take s w (f tag p q a b x)

theorem select_ok (hs : val z i s = 2^size m P N) (r : Fin P) (x y : Fin N)
    {w : E} {f : Body} {F : Record N → Nat → Nat → Words.Expr}
    (hf : ∀ tag p q a b u v w, Targets z i (MixedInput.inputs m P N) w (f tag p q a b u v w)
      (F ⟨val z i tag, val z i p, val z i q, val z i a, val z i b, fun _ => 0⟩
        (val z i u) (val z i v))) :
    Targets z i (MixedInput.inputs m P N) w (select s w f) (MixedProbe.readWords m P r x y F) := by
  have h (j : Nat) (hj : j < 5) : j + (N+5)*r.val < (N+5)*P := by
    have := Nat.mul_le_mul_left (N+5) r.isLt
    rw [Nat.mul_succ] at this
    omega
  unfold select MixedProbe.readWords header
  apply take_ok hs (h 0 (by decide)); intro tag _
  apply take_ok hs (h 1 (by decide)); intro p _
  apply take_ok hs (h 2 (by decide)); intro q _
  apply take_ok hs (h 3 (by decide)); intro a _
  apply take_ok hs (h 4 (by decide)); intro b _
  apply take_ok hs (MixedProbe.imageField_lt r x); intro u _
  apply take_ok hs (MixedProbe.imageField_lt r y)
  exact hf tag p q a b u

#print axioms select_ok
end Head
end CCV.ProbeCursor
