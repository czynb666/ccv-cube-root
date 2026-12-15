import CCV.Slots.Table
import CCV.Slots.Product
import CCV.Slots.Recip

namespace CCV.Slots

open CCV.Ball CCV.Spin CCV.Spin.Coordinates

variable {L n m j : Nat} {V : Type} [Space V] {D e : Rat}

section Operators

variable (R : Rep n V) {C : Nat → Mat n} {s : Mat n}

/-- The right inverse obtained by convolution must coincide on the entire
    finite space with the left inverse given by triangular substitution. -/
theorem lift_invCoeff (L : Nat) (hc : det (C 0) ≠ 0) (hs : det s ≠ 0) :
    Box.lift (L := L) R (invCoeff C) (inv s) = Box.backsolve R C s := by
  have h := lift_mul_id (L := L) R C (invCoeff C) s (inv s)
    (fun k _ => mulTest_invCoeff R C hc k) (R.inv_pair hs).1
  funext u
  exact ((Box.lift_inv R C s L hc hs).2 _).symm.trans
    (congrArg (Box.backsolve R C s) (h u))

theorem invPair_coeff (L : Nat) (hc : det (C 0) ≠ 0) (hs : det s ≠ 0) :
    InvPair (Box.lift (L := L) R C s) (Box.lift R (invCoeff C) (inv s)) := by
  rw [lift_invCoeff R L hc hs]; exact Box.lift_inv R C s L hc hs

end Operators

namespace Table

def inverse (a : Table L m) : Table L m := pack L (invCoeff a.coeff)

theorem inverse_coeff (a : Table L m) {k : Nat} (hk : k ≤ L) :
    a.inverse.coeff k = invCoeff a.coeff k :=
  coeff_pack hk (invCoeff_centered _ (fun i _ => a.coeff_centered i))

theorem inverse_zero (a : Table L m) : a.inverse.coeff 0 = inv (a.coeff 0) := by
  rw [inverse_coeff _ (Nat.zero_le _), invCoeff_zero]

theorem inverse_lift (R : Rep (m+1) V) {a : Table L m} {s : Mat (m+1)}
    (hc : det (a.coeff 0) ≠ 0) (hs : det s ≠ 0) :
    Box.lift (L := L) R a.inverse.coeff (inv s) = Box.backsolve R a.coeff s := by
  rw [lift_trunc R (fun _ hk => a.inverse_coeff hk), lift_invCoeff R L hc hs]

theorem frozen_inverse (R : Rep (m+1) V) {a : Table L m} {s : Mat (m+1)} (y : Data m)
    (hc : det (a.coeff 0) ≠ 0) (hs : det s ≠ 0) :
    let E := sub (decode y) (inv (a.coeff 0))
    Box.lift (L := L) R (a.inverse.freeze y).coeff (add (inv s) E) =
      fun u => addV (Box.backsolve R a.coeff s u) (Box.diag (R.op E) u) := by
  have h := a.inverse.freeze_lift R (inv s) y
  rw [inverse_lift R hc hs, defect, inverse_zero] at h
  exact h

end Table

namespace Aligned

variable {R : Rep (m+1) V} {X s : Mat (m+1)} {a : Table L m}

theorem definite (h : Aligned R D e j X a s) (hD : 0 < D) (he : 0 ≤ e)
    (hb : 2*(j : Rat)*D*e ≤ 1/6) (hl : Lower (1/D) (R.op X)) :
    R.PD (a.coeff 0) ∧ R.PD s := by
  have hrate : 0 < rate .series D e j := by have := (rate_bounds .series hD he hb).1; grind
  have hh := Box.inverse_of_ball R (L := L) (C := a.coeff) (s := s) hrate
    (R.pd_of_lower (reciprocal_pos hD) hl) (h.series.sound hD he hb)
  exact ⟨hh.1, hh.2.1⟩

theorem inverse (h : Aligned R D e j X a s) (hD : 0 < D) (he : 0 ≤ e)
    (hb : 2*(j : Rat)*D*e ≤ 1/6) (hl : Lower (1/D) (R.op X)) :
    Aligned R D e j (inv X) a.inverse (inv s) := by
  have hx := R.pd_of_lower (reciprocal_pos hD) hl
  obtain ⟨hc,hs⟩ := h.definite hD he hb hl
  constructor
  · rw [Table.inverse_lift R (Rat.ne_of_gt (R.det_pos hc)) (Rat.ne_of_gt (R.det_pos hs))]
    exact Box.chain_inverse R _ _ h.series hx hc hs
  · rw [Table.inverse_zero]
    exact h.center.inverse (R.op_sa _) (R.pd_psd hx) (fun _ => R.op_sa _)
      (R.inv_pair_of_pd hx) (R.inv_pair_of_pd hc)

end Aligned

#print axioms lift_invCoeff
#print axioms invPair_coeff
#print axioms Table.inverse_lift
#print axioms Table.frozen_inverse
#print axioms Aligned.definite
#print axioms Aligned.inverse

end CCV.Slots
