import CCV.Spin.ActionJordan

namespace CCV.Spin

open CCV.Ball

variable {n : Nat} {V : Type} [Space V] (R : Rep n V) {A : Mat n}

include R in
private theorem Rep.norm_pos_of_ip_ne {t u : V} (h : ip t u ≠ 0) : 0 < N u := by
  have hn : N u ≠ 0 := fun e => h (R.null e t)
  have := N_nonneg u
  grind

theorem Rep.q_addV (A : Mat n) (u v : V) :
    q (R.op A) (addV u v) = q (R.op A) u + 2 * ip u (R.op A v) + q (R.op A) v := by
  unfold q
  rw [R.op_addV, ip_add_left, ip_add_right, ip_add_right, R.op_sa A v u, ip_symm (R.op A v) u]
  grind

/-- The quadratic equation for the action, tested at an arbitrary vector. -/
theorem Rep.q_norm_identity (A : Mat n) (u : V) :
    q (R.op A) u * (2 * A.a) = N (R.op A u) + det A * N u := by
  simp only [q, N, op, ip_add_left, ip_add_right, ip_smul_left, ip_smul_right,
    R.ip_W_self, R.sa A.z u u, det]
  grind

theorem Rep.q_hat_test (A : Mat n) :
    q (R.op A) (R.op (hat A) R.f) = det A * A.a := by
  rw [q, R.op_mul_hat, ip_smul_right, ip_symm, ← q, R.q_f]; rfl

theorem Rep.a_pos (h : R.PD A) : 0 < A.a := by
  rw [← R.q_f A]
  exact h R.f (by rw [R.unit]; decide)

/-- Testing at the adjugate applied to `f` needs no eigenvectors or square roots. -/
theorem Rep.det_pos (h : R.PD A) : 0 < det A := by
  have ha := R.a_pos h
  have hf : ip R.f (R.op (hat A) R.f) = A.a := R.q_f (hat A)
  apply (Rat.mul_lt_mul_right ha).mp
  rw [Rat.zero_mul, ← R.q_hat_test]
  exact h _ (R.norm_pos_of_ip_ne (t := R.f) (by rw [hf]; exact Rat.ne_of_gt ha))

theorem Rep.pd_of_pos (ha : 0 < A.a) (hd : 0 < det A) : R.PD A := by
  intro u hu
  apply (Rat.mul_lt_mul_right (show 0 < 2 * A.a by grind)).mp
  rw [Rat.zero_mul, R.q_norm_identity]
  have := N_nonneg (R.op A u)
  have := Rat.mul_pos hd hu
  grind

theorem Rep.pd_iff : R.PD A ↔ 0 < A.a ∧ 0 < det A :=
  ⟨fun h => ⟨R.a_pos h, R.det_pos h⟩, fun h => R.pd_of_pos h.1 h.2⟩

theorem Rep.pd_psd (h : R.PD A) : PSD (R.op A) := by
  intro u
  by_cases e : N u = 0
  · rw [q, ip_symm, R.null e]; exact Rat.le_refl
  exact Rat.le_of_lt (h u (by have := N_nonneg u; grind))

theorem Rep.det_nonneg (h : PSD (R.op A)) : 0 ≤ det A := by
  have ha := h R.f
  rw [R.q_f] at ha
  by_cases e : A.a = 0
  · -- At zero scalar part the mixed term still detects the determinant.
    have ht := h (addV R.f (R.op (hat A) R.f))
    rw [R.q_addV, R.q_f, R.q_hat_test, R.op_mul_hat, ip_smul_right, ← N, R.unit, e] at ht
    grind
  apply Rat.le_of_mul_le_mul_right _ (show 0 < A.a by grind)
  rw [Rat.zero_mul, ← R.q_hat_test]
  exact h _

theorem Rep.psd_of_nonneg (ha : 0 ≤ A.a) (hd : 0 ≤ det A) : PSD (R.op A) := by
  intro u
  have hn := N_nonneg (R.op A u)
  have hd' := Rat.mul_nonneg hd (N_nonneg u)
  by_cases e : A.a = 0
  · have ht := R.q_norm_identity A u
    rw [e] at ht
    have hz : N (R.op A u) = 0 := by grind
    rw [q, R.null hz]; exact Rat.le_refl
  apply Rat.le_of_mul_le_mul_right _ (show 0 < 2 * A.a by grind)
  rw [Rat.zero_mul, R.q_norm_identity]
  grind

theorem Rep.psd_iff : PSD (R.op A) ↔ 0 ≤ A.a ∧ 0 ≤ det A := by
  refine ⟨fun h => ⟨?_, R.det_nonneg h⟩, fun h => R.psd_of_nonneg h.1 h.2⟩
  rw [← R.q_f A]
  exact h R.f

theorem Rep.inv_pair_of_pd (h : R.PD A) : InvPair (R.op A) (R.op (inv A)) :=
  R.inv_pair (Rat.ne_of_gt (R.det_pos h))

theorem Rep.inv_pd (h : R.PD A) : R.PD (inv A) := by
  intro u hu
  have hi := (R.inv_pair_of_pd h).1
  have hn : ip (R.op A u) (R.op (inv A) u) ≠ 0 := by
    rw [← R.op_sa A, hi]
    exact Rat.ne_of_gt hu
  have ht := h _ (R.norm_pos_of_ip_ne hn)
  rw [q, hi, ip_symm] at ht
  exact ht

#print axioms Rep.q_norm_identity
#print axioms Rep.a_pos
#print axioms Rep.det_pos
#print axioms Rep.pd_iff
#print axioms Rep.pd_psd
#print axioms Rep.psd_iff
#print axioms Rep.inv_pair_of_pd
#print axioms Rep.inv_pd

end CCV.Spin
