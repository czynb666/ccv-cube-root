import CCV.Defect.ErrorCore
import CCV.Defect.SizeBits

namespace CCV.Defect

/-- First sum `h` local budgets, then propagate them through at most `m` rows. -/
def delta (m h : Nat) : Rat := (m : Rat) * ((h : Rat) * (18 * tau (bits m h)))

private theorem bits_tau_pos (m h : Nat) : 0 < tau (bits m h) := by
  rw [tau, Rat.div_def, Rat.one_mul]
  exact Rat.inv_pos.mpr (Rat.pow_pos (by decide))

theorem tau_bits_le (m h : Nat) : tau (bits m h) ≤ 1 / 32 := by
  have hn : 32 ≤ 2 ^ bits m h :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ bits m h by unfold bits; omega)
  have hr := Rat.natCast_le_natCast.mpr hn
  simp only [Rat.natCast_pow, Rat.natCast_ofNat] at hr
  apply Rat.le_of_mul_le_mul_right _ (by decide : (0 : Rat) < 32)
  rw [Rat.div_mul_cancel (by decide)]
  have hmul := Rat.mul_le_mul_of_nonneg_left hr (Rat.le_of_lt (bits_tau_pos m h))
  rw [tau, Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (by decide)))] at hmul
  exact hmul

private theorem bits_budget {m h j : Nat} (hj : j ≤ D m h ^ 2) :
    2 * ((j : Rat) * (18 * tau (bits m h))) < 1 / (D m h : Rat) ^ 2 := by
  have hd : 0 < (D m h : Rat) := Rat.natCast_pos.mpr (by unfold D; omega)
  have hp : 0 < (2 : Rat) ^ bits m h := Rat.pow_pos (by decide)
  have hr := Rat.natCast_lt_natCast.mpr (bits_budget_nat hj)
  simp only [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat] at hr
  have hu := Rat.mul_lt_mul_of_pos_right hr (Rat.inv_pos.mpr hp)
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt hp)] at hu
  apply (Rat.lt_div_iff (Rat.pow_pos hd)).mpr
  rw [tau, Rat.div_def, Rat.one_mul]
  grind

private theorem half_of_budget {m h : Nat} {z : Rat}
    (hz : 2 * z < 1 / (D m h : Rat) ^ 2) : z < 1 / 2 := by
  have hd : 0 < (D m h : Rat) := Rat.natCast_pos.mpr (by unfold D; omega)
  have hu : 1 / (D m h : Rat) ^ 2 < 1 := by
    apply (Rat.div_lt_iff (Rat.pow_pos hd)).mpr
    rw [Rat.one_mul]
    have hn := Nat.lt_of_lt_of_le (by decide : 1 < 8 ^ 2) (Nat.pow_le_pow_left (D_ge_eight m h) _)
    simpa only [Rat.natCast_pow, Rat.natCast_ofNat] using Rat.natCast_lt_natCast.mpr hn
  apply (Rat.lt_div_iff (by decide : (0 : Rat) < 2)).mpr
  rw [Rat.mul_comm]
  grind

theorem bits_time_lt_half (m h : Nat) : (h : Rat) * (18 * tau (bits m h)) < 1 / 2 := by
  apply half_of_budget (m := m) (h := h)
  apply bits_budget
  rw [Nat.pow_two]
  exact Nat.le_trans (show h ≤ D m h by unfold D; omega)
    (Nat.le_mul_of_pos_right _ (by unfold D; omega))

theorem delta_nonneg (m h : Nat) : 0 ≤ delta m h :=
  Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg Rat.natCast_nonneg
    (Rat.mul_nonneg (by decide) (Rat.le_of_lt (bits_tau_pos m h))))

theorem two_delta_lt (m h : Nat) : 2 * delta m h < 1 / (D m h : Rat) ^ 2 := by
  have hj : m * h ≤ D m h ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (by unfold D; omega) (by unfold D; omega)
  simpa only [Rat.natCast_mul, Rat.mul_assoc, delta] using bits_budget hj

theorem delta_lt_half (m h : Nat) : delta m h < 1 / 2 := half_of_budget (two_delta_lt m h)

theorem delta_lt_one (m h : Nat) : delta m h < 1 := by
  have := delta_lt_half m h
  have : (1 : Rat) / 2 < 1 := by decide +kernel
  grind

theorem E.ratio_le_inv {e x y : Rat} (he : E e x y) (hy : 0 < y) (he1 : e < 1) :
    x / y ≤ 1 / (1 - e) := by
  have hp : 0 < 1 - e := by grind
  apply Rat.le_of_mul_le_mul_right _ hp
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hp), Rat.mul_comm]
  exact (he.ratio hy).1

theorem inv_one_sub_le {e : Rat} (h0 : 0 ≤ e) (hh : e < 1 / 2) :
    1 / (1 - e) ≤ 1 + 2 * e := by
  have h2 := (Rat.lt_div_iff (by decide : (0 : Rat) < 2)).mp hh
  have hp : 0 < 1 - e := by grind
  have gap := Rat.mul_nonneg h0 (show 0 ≤ 1 - 2 * e by grind)
  apply Rat.le_of_mul_le_mul_right _ hp
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)]
  grind

theorem ratios_of_E_delta {m h : Nat} {x y : Rat} (hx : 0 < x) (hy : 0 < y)
    (he : E (delta m h) x y) :
    x / y < 1 + 1 / (D m h : Rat) ^ 2 ∧ y / x < 1 + 1 / (D m h : Rat) ^ 2 := by
  have hxy := he.ratio_le_inv hy (delta_lt_one m h)
  have hyx := he.symm.ratio_le_inv hx (delta_lt_one m h)
  have hi := inv_one_sub_le (delta_nonneg m h) (delta_lt_half m h)
  have hd := two_delta_lt m h
  grind

theorem high_of_E_delta {m h : Nat} {x y : Rat} (he : E (delta m h) x y)
    (hx : 4 < x) : 1 < y := by
  have hh := (Rat.lt_div_iff (by decide : (0 : Rat) < 2)).mp (delta_lt_half m h)
  have hmul := Rat.mul_lt_mul_of_pos_left hx (show 0 < 1 - delta m h by grind)
  have hu := he.1
  grind

theorem low_of_E_delta {m h : Nat} {x y : Rat} (he : E (delta m h) x y)
    (hx : x < 1 / 4) : y < 1 := by
  apply Rat.not_le.mp
  intro hy
  have hh := (Rat.lt_div_iff (by decide : (0 : Rat) < 2)).mp (delta_lt_half m h)
  have hmul := Rat.mul_le_mul_of_nonneg_left hy (show 0 ≤ 1 - delta m h by grind)
  have hx4 := (Rat.lt_div_iff (by decide : (0 : Rat) < 4)).mp hx
  have hu := he.2
  grind

theorem test_of_E_delta {m h : Nat} {x y : Rat} (he : E (delta m h) x y)
    (hx : 4 < x ∨ x < 1 / 4) : 1 < y ↔ 4 < x := by
  refine ⟨fun hy => ?_, high_of_E_delta he⟩
  exact hx.resolve_right fun hlow => (Rat.not_le.mpr (low_of_E_delta he hlow)) (Rat.le_of_lt hy)

#print axioms tau_bits_le
#print axioms bits_time_lt_half
#print axioms delta_nonneg
#print axioms two_delta_lt
#print axioms delta_lt_half
#print axioms delta_lt_one
#print axioms E.ratio_le_inv
#print axioms inv_one_sub_le
#print axioms ratios_of_E_delta
#print axioms high_of_E_delta
#print axioms low_of_E_delta
#print axioms test_of_E_delta

end CCV.Defect
