import CCV.Capacity.Base

namespace CCV.Capacity

private theorem sq_nn (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -x := by grind
    have := Rat.mul_nonneg h' h'
    grind

/-- The tangent bound for a power, with no ordering assumption on `x` and `y`. -/
private theorem pow_tangent {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) (i : Nat) :
    (y + (i : Rat) * (y - x)) * x ^ i ≤ y ^ (i + 1) := by
  induction i with
  | zero => rw [Rat.pow_succ, Rat.pow_zero, Rat.pow_zero]; grind
  | succ i ih =>
    have step := Rat.mul_le_mul_of_nonneg_right ih hy
    have gap := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := i + 1))
      (sq_nn (y - x))) (Rat.pow_nonneg (n := i) hx)
    rw [Rat.pow_succ y (i + 1), Rat.pow_succ x i]
    grind

theorem bernoulli {M : Nat} (hM : 0 < M) (i : Nat) :
    1 + (i : Rat) / M ≤ beta M ^ i := by
  simp only [beta, Rat.div_def, Rat.one_mul]
  cases i with
  | zero => rw [Rat.pow_zero]; grind
  | succ i =>
    have hp := Rat.inv_pos.mpr (Rat.natCast_pos.mpr hM)
    have hy : 0 ≤ 1 + (M : Rat)⁻¹ := by grind
    have h := pow_tangent (by decide : (0 : Rat) ≤ 1) hy i
    rw [Lean.Grind.Semiring.one_pow, Rat.mul_one] at h
    rw [Rat.natCast_add]
    grind

private theorem sq_mono {x y : Rat} (hx : 0 ≤ x) (h : x ≤ y) : x * x ≤ y * y :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h hx)
    (Rat.mul_le_mul_of_nonneg_right h (Rat.le_trans hx h))

private theorem diag_step {M : Nat} (hM : 0 < M) :
    beta M ^ M ≤ beta (M + 1) ^ (M + 1) := by
  have h := pow_tangent (Rat.le_of_lt (beta_pos M)) (Rat.le_of_lt (beta_pos (M + 1))) M
  have e : beta (M + 1) + (M : Rat) * (beta (M + 1) - beta M) = 1 := by
    have hm := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr hM))
    have hn := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.succ_pos M)))
    simp only [beta, Rat.div_def, Rat.natCast_add] at hn ⊢
    grind
  rwa [e, Rat.one_mul] at h

theorem pow_two_gt {M : Nat} (hM : 8 ≤ M) : (6 : Rat) < beta M ^ (2 * M) := by
  have h : beta 8 ^ 8 ≤ beta M ^ M := by
    induction hM with
    | refl => exact Rat.le_refl
    | @step n hn ih =>
      exact Rat.le_trans ih (diag_step (Nat.lt_of_lt_of_le (by decide : 0 < 8) hn))
  rw [Nat.two_mul, ratPow_add]
  have hs := sq_mono (Rat.le_of_lt (beta_pow_pos 8 8)) h
  have h8 : (6 : Rat) < beta 8 ^ 8 * beta 8 ^ 8 := by decide +kernel
  exact Rat.not_le.mp fun h' => Rat.not_le.mpr h8 (Rat.le_trans hs h')

private theorem part_scale {M k : Nat} (hM : 0 < M) (he : M % k = 0) :
    (k : Rat) * ((↑(M / k) : Rat) / M) = 1 := by
  have e : k * (M / k) = M := by simpa only [he, Nat.zero_add] using Nat.mod_add_div M k
  rw [Rat.div_def, ← Rat.mul_assoc, ← Rat.natCast_mul, e]
  exact Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr hM))

theorem pow_upper {M : Nat} (hM : 0 < M) (he : M % 2 = 0) : beta M ^ M ≤ 4 := by
  have h := pow_tangent (Rat.le_of_lt (beta_pos M)) (by decide : (0 : Rat) ≤ 1) (M / 2)
  rw [Lean.Grind.Semiring.one_pow] at h
  have e : 2 * (1 + (↑(M / 2) : Rat) * (1 - beta M)) = 1 := by
    have hp := part_scale hM he
    rw [show ((2 : Nat) : Rat) = 2 by decide +kernel] at hp
    simp only [beta, Rat.div_def] at hp ⊢
    grind
  have hh := Rat.mul_le_mul_of_nonneg_left h (by decide : (0 : Rat) ≤ 2)
  rw [← Rat.mul_assoc, e, Rat.one_mul, Rat.mul_one] at hh
  have hs := sq_mono (Rat.le_of_lt (beta_pow_pos M (M / 2))) hh
  rw [← ratPow_add, show M / 2 + M / 2 = M by omega,
    show (2 : Rat) * 2 = 4 by decide +kernel] at hs
  exact hs

theorem pow_eighth {M : Nat} (hM : 0 < M) (he : M % 8 = 0) :
    (9 / 8 : Rat) ≤ beta M ^ (M / 8) := by
  have hp := part_scale hM he
  rw [show ((8 : Nat) : Rat) = 8 by decide +kernel] at hp
  have e : (9 / 8 : Rat) = 1 + (↑(M / 8) : Rat) / M := by grind
  rw [e]
  exact bernoulli hM _

#print axioms bernoulli
#print axioms pow_two_gt
#print axioms pow_upper
#print axioms pow_eighth

end CCV.Capacity
