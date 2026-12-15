import CCV.Capacity.Powers

namespace CCV.Capacity

variable {M t c : Nat}

private theorem scaled (hm : 0 < M) (k : Nat) : (↑(k + M) : Rat) ≤ beta M ^ k * M := by
  have h := Rat.mul_le_mul_of_nonneg_right (bernoulli hm k) (Rat.natCast_nonneg (a := M))
  rw [Rat.add_mul, Rat.one_mul, Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hm)),
    Rat.add_comm, ← Rat.natCast_add] at h
  exact h

private theorem fits_weight (hm : 0 < M) (hc : Fits M t 5 c) :
    (c : Rat) * beta M ^ t ≤ 5 * M := by
  have h := Rat.mul_le_mul_of_nonneg_left (scaled hm c) (Rat.le_of_lt (beta_pow_pos M t))
  rw [Rat.natCast_add, ← Rat.mul_assoc, ← ratPow_add] at h
  have h' : beta M ^ (t+c) ≤ beta M ^ t + 5 := hc
  have h'' := Rat.le_trans h (Rat.mul_le_mul_of_nonneg_right h' Rat.natCast_nonneg)
  grind

-- The slack in (u + 5)^2 ≤ 36u is (u - 1)(25 - u).
private theorem near_bound {u v : Rat} (h1 : 1 ≤ u) (h2 : u ≤ 25)
    (hv : 0 < v) (h : v ≤ u + 5) : v * v ≤ u * 36 := by
  have hu : 0 ≤ u - 1 := by grind
  have hu' : 0 ≤ 25 - u := by grind
  have hf := Rat.mul_nonneg hu hu'
  have g := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hv)
  have g' := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ u + 5 by grind)
  grind

private theorem near_span (hM : 8 ≤ M) (hc : Fits M t 5 c) (hu : beta M ^ t ≤ 25) :
    t + 2*c ≤ 4*M := by
  have h1 : 1 ≤ beta M ^ t := by
    simpa only [Rat.pow_zero] using pow_mono (M := M) (Nat.zero_le t)
  have hn := near_bound h1 hu (beta_pow_pos M (t+c)) hc
  have hq : (36 : Rat) < beta M ^ (4*M) := by
    have hp := pow_two_gt hM
    rw [show 4*M = 2*M + 2*M by omega, ratPow_add]
    have g := Rat.mul_lt_mul_of_pos_left hp (by decide : (0 : Rat) < 6)
    have g' := Rat.mul_lt_mul_of_pos_right hp (beta_pow_pos M (2*M))
    grind
  apply Nat.le_of_not_gt
  intro h
  have hgt := Rat.mul_lt_mul_of_pos_left hq (beta_pow_pos M t)
  have hle := Rat.mul_le_mul_of_nonneg_left (pow_mono (M := M) (Nat.le_of_lt h))
    (Rat.le_of_lt (beta_pow_pos M t))
  rw [← ratPow_add _ t (t + 2*c), show t + (t + 2*c) = (t+c)+(t+c) by omega,
    ratPow_add _ (t+c) (t+c)] at hle
  exact Rat.not_le.mpr hgt (Rat.le_trans hle hn)

private theorem far_span (hu : 25 ≤ beta M ^ t)
    (hw : (c : Rat) * beta M ^ t ≤ 5 * M) : 2*c ≤ M := by
  have h := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hu Rat.natCast_nonneg) hw
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_mul]
  change 2 * (c : Rat) ≤ M
  grind

private theorem pow_le {x y : Rat} (hx : 0 ≤ x) (h : x ≤ y) (p : Nat) : x^p ≤ y^p := by
  induction p with
  | zero => rw [Rat.pow_zero, Rat.pow_zero]; exact Rat.le_refl
  | succ p ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih hx)
      (Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (Rat.le_trans hx h)))

-- Raise Bernoulli at k to power p before using the weight at t ≥ k*p.
private theorem weighted {k p : Nat} (hm : 0 < M) (hk : k*p ≤ t)
    (hw : (c : Rat) * beta M ^ t ≤ 5 * M) : c * (k + M)^p ≤ 5 * M^(p+1) := by
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_mul 5, Rat.natCast_pow]
  have hmp : 0 ≤ (M : Rat)^p := Rat.pow_nonneg Rat.natCast_nonneg
  calc
    _ ≤ (c : Rat) * (beta M ^ k * M)^p :=
      Rat.mul_le_mul_of_nonneg_left (pow_le Rat.natCast_nonneg (scaled hm k) p) Rat.natCast_nonneg
    _ = (c : Rat) * beta M ^ (k*p) * (M : Rat)^p := by
      rw [Lean.Grind.CommSemiring.mul_pow, ratPow_mul, Rat.mul_assoc]
    _ ≤ (c : Rat) * beta M ^ t * (M : Rat)^p :=
      Rat.mul_le_mul_of_nonneg_right
        (Rat.mul_le_mul_of_nonneg_left (pow_mono hk) Rat.natCast_nonneg) hmp
    _ ≤ 5 * (M : Rat) * (M : Rat)^p := Rat.mul_le_mul_of_nonneg_right hw hmp
    _ = _ := by rw [Rat.pow_succ, Rat.mul_assoc, Rat.mul_comm (M : Rat)]; rfl

/-- Linear and cubic gap budgets for a single feasible transfer. -/
theorem energy (hM : 8 ≤ M) (hc : Fits M t 5 c) :
    c*(t+2*c) ≤ 8*M^2 ∧ c*(t+2*c)^3 ≤ 135*M^4 := by
  by_cases hu : beta M ^ t ≤ 25
  · have hs := near_span hM hc hu
    have h2 : c ≤ 2*M := by omega
    constructor
    · calc
        _ ≤ 2*M*(4*M) := Nat.mul_le_mul h2 hs
        _ = 8*M^2 := by grind
    · calc
        _ ≤ 2*M*(4*M)^3 := Nat.mul_le_mul h2 (Nat.pow_le_pow_left hs 3)
        _ = 128*M^4 := by grind
        _ ≤ 135*M^4 := Nat.mul_le_mul_right _ (by decide)
  · have hm : 0 < M := by omega
    have hw := fits_weight hm hc
    have hs := far_span (Rat.le_of_lt (Rat.not_le.mp hu)) hw
    constructor
    · have h := weighted (k := t) (p := 1) hm (by omega) hw
      rw [Nat.pow_one] at h
      calc
        _ ≤ c*(t+M) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hs _)
        _ ≤ 5*M^2 := h
        _ ≤ 8*M^2 := Nat.mul_le_mul_right _ (by decide)
    · have h := weighted (k := t/3) (p := 3) hm (by omega) hw
      have ht : t + 2*c ≤ 3*(t/3 + M) := by omega
      calc
        _ ≤ c*(3*(t/3 + M))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 3)
        _ = 27*(c*(t/3 + M)^3) := by rw [Nat.mul_pow, Nat.mul_left_comm]
        _ ≤ 27*(5*M^4) := Nat.mul_le_mul_left _ h
        _ = 135*M^4 := by rw [← Nat.mul_assoc]

#print axioms energy

end CCV.Capacity
