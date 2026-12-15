import Init

namespace CCV.Four

private theorem quad_nonneg (z : Rat) : 0 ≤ z * z := by
  by_cases h : 0 ≤ z
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -z := by grind
    have := Rat.mul_nonneg hn hn
    grind

/-- Subadditivity of the quadratic perspective, with signed numerators. -/
theorem sq_div_add_le (u v : Rat) {s t : Rat} (hs : 0 < s) (ht : 0 < t) :
    (u + v) * (u + v) / (s + t) ≤ u * u / s + v * v / t := by
  have hst : 0 < s + t := by grind
  have hscale : (u * u / s + v * v / t) * (s * t) = u * u * t + v * v * s := by
    rw [Rat.add_mul, ← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt hs),
      Rat.mul_comm s t, ← Rat.mul_assoc (v * v / t), Rat.div_mul_cancel (Rat.ne_of_gt ht)]
  apply Rat.le_of_mul_le_mul_right _ hst
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hst)]
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos hs ht)
  rw [Rat.mul_assoc _ (s + t), Rat.mul_comm (s + t), ← Rat.mul_assoc _ (s * t), hscale]
  have := quad_nonneg (u * t - v * s)
  grind

/-- Removing the chosen coordinate from a sum of squares leaves a linear
part and a single quadratic perspective in the normalized determinant. -/
theorem twice_quad_div (m x q : Rat) (h : 0 < m - x) :
    2 * (((m * m - q) / 2) / (m - x)) = m + x - (q - x * x) / (m - x) := by
  rw [Rat.div_def ((m * m - q) / 2), ← Rat.mul_assoc, Rat.mul_comm 2,
    Rat.div_mul_cancel (by decide : (2 : Rat) ≠ 0), Rat.div_def]
  have : (m + x) * (m - x) * (m - x)⁻¹ = m + x := by
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt h), Rat.mul_one]
  grind

#print axioms sq_div_add_le
#print axioms twice_quad_div

end CCV.Four
