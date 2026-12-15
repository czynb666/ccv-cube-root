import CCV.Pressure.Base

namespace CCV.Pressure

open Lean.Grind

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
  [OrderedRing K] {x y z : K}

omit [Std.LawfulOrderLT K] in
theorem pos_mul (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  simpa only [Semiring.mul_zero] using OrderedRing.mul_lt_mul_of_pos_left hy hx

theorem mul_le_l (h : x ≤ y) (hz : 0 ≤ z) : z * x ≤ z * y := by
  by_cases hxy : x = y
  · grind
  by_cases h0 : z = 0
  · grind
  have := OrderedRing.mul_lt_mul_of_pos_left (show x < y by grind) (show 0 < z by grind)
  grind

theorem mul_le_r (h : x ≤ y) (hz : 0 ≤ z) : x * z ≤ y * z := by
  rw [CommSemiring.mul_comm x, CommSemiring.mul_comm y]
  exact mul_le_l h hz

theorem nn_mul (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  simpa only [Semiring.mul_zero] using mul_le_l hy hx

theorem pos_inv (hx : 0 < x) : 0 < x⁻¹ := by
  have h1 := OrderedRing.zero_lt_one (R := K)
  have hi := Field.mul_inv_cancel (show x ≠ 0 by grind)
  by_cases h : x⁻¹ ≤ 0
  · have := mul_le_l h (show 0 ≤ x by grind)
    grind
  grind

theorem pos_div (hx : 0 < x) (hy : 0 < y) : 0 < x / y := by
  rw [Field.div_eq_mul_inv]
  exact pos_mul hx (pos_inv hy)

theorem div_cancel_pos (x : K) (hz : 0 < z) : x / z * z = x := by
  rw [Field.div_eq_mul_inv, Semiring.mul_assoc, CommSemiring.mul_comm z⁻¹,
    Field.mul_inv_cancel (by grind), Semiring.mul_one]

theorem cancel_le (hz : 0 < z) : x * z ≤ y * z ↔ x ≤ y := by
  refine ⟨fun h => ?_, fun h => mul_le_r h (by grind)⟩
  by_cases h' : y < x
  · have := OrderedRing.mul_lt_mul_of_pos_right h' hz
    grind
  grind

theorem div_le (hz : 0 < z) : x / z ≤ y ↔ x ≤ y * z := by
  rw [← cancel_le (x := x / z) hz, div_cancel_pos x hz]

theorem le_div (hz : 0 < z) : x ≤ y / z ↔ x * z ≤ y := by
  rw [← cancel_le (x := x) hz, div_cancel_pos y hz]

theorem div_lt (hz : 0 < z) : x / z < y ↔ x < y * z := by
  have := le_div (x := y) (y := x) hz
  grind

theorem lt_div (hz : 0 < z) : x < y / z ↔ x * z < y := by
  have := div_le (x := y) (y := x) hz
  grind

end CCV.Pressure
