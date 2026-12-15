import CCV.Spin.ActionPositive
import CCV.Ball.Order

namespace CCV.Spin

open CCV.Ball

variable {n : Nat} {V : Type} [Space V] (R : Rep n V) {A B C D : Mat n} {r : Rat}

/-- Even a right inverse forces a nonzero determinant. Otherwise the adjugate
    vanishes on the whole space and its scalar part vanishes at `f`. -/
theorem Rep.det_ne_of_right_inverse {X : V → V} (h : ∀ u, R.op A (X u) = u) : det A ≠ 0 := by
  intro hd
  have hz (u : V) : ip R.f (R.op (hat A) u) = 0 := by
    have e := R.op_hat_mul A (X u)
    rw [h, hd] at e
    rw [e, ip_smul_right, Rat.zero_mul]
  have ha : A.a = 0 := (R.q_f (hat A)).symm.trans (hz R.f)
  have he := hz (X R.f)
  have hi : ip R.f (R.op A (X R.f)) = 1 := by rw [h]; exact R.unit
  rw [R.op_hat, ip_sub_right, ip_smul_right, ha] at he
  rw [op, ip_add_right, ip_smul_right, ha] at hi
  grind

theorem Rep.invertible_iff : (∃ X, InvPair (R.op A) X) ↔ det A ≠ 0 :=
  ⟨fun ⟨_, h⟩ => R.det_ne_of_right_inverse h.1, fun h => ⟨_, R.inv_pair h⟩⟩

theorem Rep.le_refl (A : Mat n) : R.LE A A := fun _ => Rat.le_refl

theorem Rep.le_trans (hab : R.LE A B) (hbc : R.LE B C) : R.LE A C :=
  fun u => Rat.le_trans (hab u) (hbc u)

theorem Rep.le_iff_psd : R.LE A B ↔ PSD (R.op (sub B A)) := by
  unfold LE PSD
  apply forall_congr'
  intro u
  rw [R.q_sub]
  grind

theorem Rep.le_iff : R.LE A B ↔ A.a ≤ B.a ∧ 0 ≤ det (sub B A) := by
  rw [R.le_iff_psd, R.psd_iff]
  change 0 ≤ B.a - A.a ∧ _ ↔ _
  grind

theorem Rep.zero_le_iff : R.LE (scalar 0) A ↔ PSD (R.op A) := by
  unfold LE PSD
  simp only [R.q_scalar, Rat.zero_mul]

theorem Rep.pd_nonneg (h : R.PD A) : R.LE (scalar 0) A :=
  R.zero_le_iff.mpr (R.pd_psd h)

theorem Rep.add_mono (hab : R.LE A B) (hcd : R.LE C D) :
    R.LE (Spin.add A C) (Spin.add B D) := by
  intro u
  rw [R.q_add, R.q_add]
  have := hab u
  have := hcd u
  grind

theorem Rep.scl_mono (hr : 0 ≤ r) (hab : R.LE A B) : R.LE (scl r A) (scl r B) := by
  intro u
  rw [R.q_scl, R.q_scl]
  exact Rat.mul_le_mul_of_nonneg_left (hab u) hr

theorem Rep.compress_mono (S : Mat n) (h : R.LE A B) :
    R.LE (compress S A) (compress S B) := by
  intro u
  rw [R.q_compress, R.q_compress]
  exact h (R.op S u)

theorem Rep.inv_antitone (ha : R.PD A) (hb : R.PD B) (h : R.LE A B) :
    R.LE (inv B) (inv A) :=
  inverse_order (R.op_sa A) (R.pd_psd ha) (R.inv_pair_of_pd hb).1 (R.inv_pair_of_pd ha).1 h

theorem Rep.scalar_pd (hr : 0 < r) : R.PD (scalar r) := by
  intro u hu
  rw [R.q_scalar]
  exact Rat.mul_pos hr hu

theorem Rep.scl_pd (hr : 0 < r) (ha : R.PD A) : R.PD (scl r A) := by
  intro u hu
  rw [R.q_scl]
  exact Rat.mul_pos hr (ha u hu)

theorem Rep.hat_pd (ha : R.PD A) : R.PD (hat A) := by
  intro u hu
  have h := R.inv_pd ha u hu
  rw [inv, R.q_scl] at h
  apply (Rat.mul_lt_mul_right (Rat.inv_pos.mpr (R.det_pos ha))).mp
  rwa [Rat.zero_mul, Rat.mul_comm]

theorem Rep.add_nonneg (ha : R.PD A) (hb : R.LE (scalar 0) B) : R.PD (Spin.add A B) := by
  intro u hu
  rw [R.q_add]
  have := ha u hu
  have := R.zero_le_iff.mp hb u
  grind

theorem Rep.add_pd (ha : R.PD A) (hb : R.PD B) : R.PD (Spin.add A B) :=
  R.add_nonneg ha (R.pd_nonneg hb)

#print axioms Rep.invertible_iff
#print axioms Rep.le_iff
#print axioms Rep.add_mono
#print axioms Rep.scl_mono
#print axioms Rep.compress_mono
#print axioms Rep.inv_antitone
#print axioms Rep.scalar_pd
#print axioms Rep.scl_pd
#print axioms Rep.hat_pd
#print axioms Rep.add_pd

end CCV.Spin
