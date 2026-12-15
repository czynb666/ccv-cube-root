import CCV.Capacity.Base

namespace CCV.Capacity

private theorem cap_mul_beta_pow (M a t : Nat) : cap M a * beta M ^ t = cap M (a+t) := by
  rw [cap, cap, ratPow_add, Rat.mul_assoc]

-- Clearing the two positive denominators uses x * (1/x + 1/y) = u + 1.
private theorem parallel_le_of_ratio {x y z u : Rat} (hx : 0 < x) (hy : 0 < y)
    (hr : y * u = x) (h : x ≤ z * (u + 1)) : (x⁻¹ + y⁻¹)⁻¹ ≤ z := by
  have hp : 0 < x⁻¹ + y⁻¹ := by
    have hle : x⁻¹ ≤ x⁻¹ + y⁻¹ := by
      simpa only [Rat.add_zero] using
        (Rat.add_le_add_left (c := x⁻¹)).mpr (Rat.le_of_lt (Rat.inv_pos.mpr hy))
    exact Rat.not_le.mp fun k => Rat.not_le.mpr (Rat.inv_pos.mpr hx) (Rat.le_trans hle k)
  have hu : x * y⁻¹ = u := by
    rw [← hr, Rat.mul_comm y, Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hy), Rat.mul_one]
  refine Rat.le_of_mul_le_mul_left ?_ hp
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt hp)]
  refine Rat.le_of_mul_le_mul_left ?_ hx
  rw [Rat.mul_one, ← Rat.mul_assoc, Rat.mul_comm _ z, Rat.mul_add,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt hx), hu, Rat.add_comm]
  exact h

/-- The two ideal same-colour outputs before the half-unit correction. -/
theorem pair_bounds {M a b c : Nat} (hM : 0 < M) (hab : b ≤ a)
    (hc : Fits M (a-b) 1 c) (hx : ¬ Fits M (a-b) 1 (c+1)) :
    cap M a + cap M b ≤ cap M (a+c+1) ∧
      ((cap M a)⁻¹ + (cap M b)⁻¹)⁻¹ ≤ cap M (b-c) := by
  have hr : cap M b * beta M ^ (a-b) = cap M a := by
    rw [cap_mul_beta_pow, Nat.add_sub_of_le hab]
  constructor
  · change ¬ beta M ^ (a-b+(c+1)) ≤ beta M ^ (a-b) + 1 at hx
    have h := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt (Rat.not_le.mp hx))
      (Rat.le_of_lt (cap_pos hM b))
    rw [Rat.mul_add, hr, Rat.mul_one, cap_mul_beta_pow, ← Nat.add_assoc,
      Nat.add_sub_of_le hab, ← Nat.add_assoc] at h
    exact h
  · refine parallel_le_of_ratio (cap_pos hM a) (cap_pos hM b) hr ?_
    -- Truncation at zero can only reduce the exponent needed to reach a.
    have he : a - (b-c) ≤ a-b+c := by omega
    have h := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (pow_mono (M := M) he) hc)
      (Rat.le_of_lt (cap_pos hM (b-c)))
    rw [cap_mul_beta_pow, Nat.add_sub_of_le (Nat.le_trans (Nat.sub_le b c) hab)] at h
    exact h

#print axioms pair_bounds

end CCV.Capacity
