import Init

namespace CCV.Four

variable {n : Nat}

def sigma (n : Nat) : Rat := (n : Rat) / (2 * ((n : Rat) - 1))

theorem charge_denom_pos (hn : 2 ≤ n) : 0 < (n : Rat) - 1 := by
  have : (2 : Rat) ≤ n := Rat.natCast_le_natCast.mpr hn
  grind

private theorem sigma_denom_pos (hn : 2 ≤ n) : 0 < 2 * ((n : Rat) - 1) :=
  Rat.mul_pos (by decide) (charge_denom_pos hn)

theorem sigma_pos (hn : 2 ≤ n) : 0 < sigma n := by
  rw [sigma, Rat.div_def]
  exact Rat.mul_pos (Rat.natCast_pos.mpr (by omega)) (Rat.inv_pos.mpr (sigma_denom_pos hn))

theorem sigma_le_one (hn : 2 ≤ n) : sigma n ≤ 1 := by
  have : (2 : Rat) ≤ n := Rat.natCast_le_natCast.mpr hn
  apply Rat.le_of_mul_le_mul_right _ (sigma_denom_pos hn)
  rw [sigma, Rat.div_mul_cancel (Rat.ne_of_gt (sigma_denom_pos hn))]
  grind

theorem inv_sigma_le_two (hn : 2 ≤ n) : 1 / sigma n ≤ 2 := by
  apply Rat.le_of_mul_le_mul_right _ (sigma_pos hn)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (sigma_pos hn))]
  apply Rat.le_of_mul_le_mul_right _ (sigma_denom_pos hn)
  rw [sigma, Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt (sigma_denom_pos hn))]
  grind

theorem uniform_mass_eq (hn : 2 ≤ n) (t : Rat) :
    (n : Rat) * (t / ((n : Rat) - 1)) = t + t / ((n : Rat) - 1) := by
  have : t / ((n : Rat) - 1) * ((n : Rat) - 1) = t :=
    Rat.div_mul_cancel (Rat.ne_of_gt (charge_denom_pos hn))
  grind

theorem uniform_mass_sigma (n : Nat) (t : Rat) :
    (n : Rat) * (t / ((n : Rat) - 1)) = 2 * sigma n * t := by
  rw [sigma, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
  have := Rat.mul_inv_cancel (2 : Rat) (by decide)
  grind

/-- Shift all coordinates by `u`. The two expressions for the total shift
separate the linear term from the determinant of the uniform vector. -/
theorem charge_quad (M Q N u t s : Rat) (hu : N * u = t + u) (hs : N * u = 2 * s * t) :
    ((M + N * u) * (M + N * u) - (Q + 2 * u * M + N * (u * u))) / 2 =
      (M * M - Q) / 2 + t * M + s * t * t := by
  have : (t + u) * t = 2 * s * t * t := by rw [← hu, hs]
  rw [← Rat.mul_assoc N u u, hu]
  have h := Rat.mul_inv_cancel (2 : Rat) (by decide)
  rw [Rat.div_def, Rat.div_def]
  grind

/-- The second slot is a quotient: bound both sides with its new denominator. -/
theorem charge_bounds {A B M D s t : Rat} (hA : 0 < A) (hab : A * B = D)
    (hlo : B ≤ M) (hhi : M ≤ A + B) (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) :
    B ≤ (D + t * M + s * t * t) / (A + t) ∧
    (D + t * M + s * t * t) / (A + t) ≤ B + t := by
  have hp : 0 < A + t := by grind
  constructor
  · apply Rat.le_of_mul_le_mul_right _ hp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)]
    have := Rat.mul_le_mul_of_nonneg_left hlo ht
    have := Rat.mul_nonneg (Rat.mul_nonneg hs ht) ht
    grind
  · apply Rat.le_of_mul_le_mul_right _ hp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)]
    have := Rat.mul_le_mul_of_nonneg_left hhi ht
    have := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right hs' ht) ht
    grind

#print axioms sigma_pos
#print axioms sigma_le_one
#print axioms inv_sigma_le_two
#print axioms charge_quad
#print axioms charge_bounds

end CCV.Four
