import CCV.MixedSchedule.Base

namespace CCV.MixedSchedule.Readout

open Ball Spin Spin.Mixed

variable {n : Nat} {V : Type} [Space V] (R : Rep n V) {A B : Mat n}

private theorem reverse_inv (ha : R.PD A) (hb : R.PD B) :
    R.LE (inv A) (inv B) ↔ R.LE B A := by
  refine ⟨fun h => ?_, R.inv_antitone hb ha⟩
  have e := R.inv_antitone (R.inv_pd ha) (R.inv_pd hb) h
  rwa [inv_inv (Rat.ne_of_gt (R.det_pos ha)), inv_inv (Rat.ne_of_gt (R.det_pos hb))] at e

/-- This is an order test on the whole matrix, even on a non-scalar bit row. -/
theorem bit_test (ha : R.PD A) :
    R.LE (bounded A) (inv (scalar 4)) ↔
      3*A.a ≤ 1 ∧ 9*dot A.z A.z ≤ (1-3*A.a)*(1-3*A.a) := by
  have shift : R.LE (scalar 4) (shiftI (inv A)) ↔ R.LE (scalar 3) (inv A) := by
    unfold Rep.LE shiftI
    apply forall_congr'
    intro u
    rw [R.q_scalar, R.q_add, R.q_scalar, R.q_scalar]; grind
  have unshift : R.LE (scalar 3) (inv A) ↔ R.LE A (scalar (1/3)) := by
    have e := reverse_inv R (R.scalar_pd (by decide +kernel : (0 : Rat) < 1/3)) ha
    rwa [inv_scalar, show (1/3 : Rat)⁻¹ = 3 by decide +kernel] at e
  rw [bounded, reverse_inv R (shift_pd R (R.inv_pd ha)) (R.scalar_pd (by decide)),
    shift, unshift, R.le_iff]
  simp only [scalar, det, sub, dot_sub_left, dot_sub_right, dot_zero_left, dot_zero_right]
  grind

private theorem cut {u v t : Rat} (ht : 0 < t) (e : u + v/t = 1) :
    R.LE (scalar u) (inv (scalar 4)) ↔ 3*t ≤ 4*v := by
  rw [inv_scalar, scalar_le R, show (4 : Rat)⁻¹ = 1/4 by decide +kernel]
  have h := congrArg (· * t) e
  rw [Rat.add_mul, Rat.div_mul_cancel (Rat.ne_of_gt ht)] at h
  constructor
  · intro hu
    have := Rat.mul_le_mul_of_nonneg_right hu (Rat.le_of_lt ht)
    grind
  · intro _; apply Rat.le_of_mul_le_mul_right _ ht; grind

theorem shift_det (A : Mat n) :
    det (shiftI A) = (1 + A.a)*(1 + A.a) - dot A.z A.z := by
  simp only [shiftI, det, add, scalar, dot_plus_left, dot_plus_right, dot_zero_left,
    dot_zero_right, Rat.zero_add]

/-- Apply the resolvent identity to a single test vector. The adjugate
    exchanges P and Q, so the P test has a minus sign and Q has a plus. -/
theorem p_test (hn : 2 ≤ n) (ha : R.PD A) (hc : Centered A) (i : Fin n) :
    R.LE (scalar (ellP i (bounded A))) (inv (scalar 4)) ↔
      3*det (shiftI A) ≤ 4*(1 + A.a - d n * A.z i) := by
  apply cut R (R.det_pos (shift_pd R ha))
  have e : ellP i (bounded A) + ellP i (inv (shiftI A)) = ellP i (scalar 1) := by
    rw [R.ellP_test hn, R.ellP_test hn, R.ellP_test hn, ← Rat.mul_add, resolvent R ha,
      R.q_scalar, Rat.one_mul]
  rw [ellP_inv, shiftI, ellQ_add, ellQ_scalar, ellQ_centered i hc, ellP_scalar] at e
  rw [show 1 + A.a - d n * A.z i = 1 + (A.a - d n * A.z i) by grind]
  exact e

theorem q_test (hn : 2 ≤ n) (ha : R.PD A) (hc : Centered A) (i : Fin n) :
    R.LE (scalar (ellQ i (bounded A))) (inv (scalar 4)) ↔
      3*det (shiftI A) ≤ 4*(1 + A.a + d n * A.z i) := by
  apply cut R (R.det_pos (shift_pd R ha))
  have e : ellQ i (bounded A) + ellQ i (inv (shiftI A)) = ellQ i (scalar 1) := by
    rw [R.ellQ_test hn, R.ellQ_test hn, R.ellQ_test hn, ← Rat.mul_add, resolvent R ha,
      R.q_scalar, Rat.one_mul]
  rw [ellQ_inv, shiftI, ellP_add, ellP_scalar, ellP_centered i hc, ellQ_scalar] at e
  rw [Rat.add_assoc]
  exact e

#print axioms bit_test
#print axioms p_test
#print axioms q_test

end CCV.MixedSchedule.Readout
