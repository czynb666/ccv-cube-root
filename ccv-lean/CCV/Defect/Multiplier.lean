import CCV.Defect.Basic

namespace CCV.Defect

/-- Pointwise output of the finite-ratio estimate, without an operator or a norm. -/
structure Tail (B : Nat) (P s : Rat) : Prop where
  lo : 8 / 9 ≤ s
  hi : s ≤ 9 / 8
  lower : -(1 / 4 : Rat)^B ≤ P - s
  upper : P - s ≤ (1 / 4 : Rat)^B

structure Multiplier (u t s : Rat) : Prop where
  lo : 1 / 2 ≤ t
  hi : t ≤ 2
  err : Near (4 * u) t s

theorem binary_pos (j : Nat) : 0 < tau j := by
  rw [tau, Rat.div_def, Rat.one_mul]
  exact Rat.inv_pos.mpr (Rat.pow_pos (by decide))

theorem binary_succ (j : Nat) : tau (j+1) = tau j * (1 / 2) := by
  simp only [tau, Rat.pow_succ, Rat.div_def, Rat.one_mul, Rat.inv_mul_rev, Rat.mul_comm]

theorem quarter_le_binary (B : Nat) : (1 / 4 : Rat)^B ≤ tau B := by
  induction B with
  | zero => rw [tau, Rat.pow_zero, Rat.pow_zero]; decide +kernel
  | succ n ih =>
    rw [Rat.pow_succ, binary_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih (by decide +kernel))
      (Rat.mul_le_mul_of_nonneg_left (by decide +kernel) (Rat.le_of_lt (binary_pos n)))

variable {B : Nat} {P s y z : Rat}

theorem Tail.near (h : Tail B P s) : Near (tau B) P s := by
  have ht := quarter_le_binary B
  have hl := h.lower
  have hu := h.upper
  unfold Near
  grind

private theorem small_poly {u : Rat} (hu : u ≤ 1 / 32) (h : Near u P s)
    (lo : 8 / 9 ≤ s) (hi : s ≤ 9 / 8) : 1 / 2 ≤ P ∧ P ≤ 3 / 2 := by
  have h1 : (1/2 : Rat) + 1/32 ≤ 8/9 := by decide +kernel
  have h2 : (9/8 : Rat) + 1/32 ≤ 3/2 := by decide +kernel
  unfold Near at h
  grind

theorem Tail.poly_range (h : Tail B P s) (hu : tau B ≤ 1 / 32) :
    1 / 2 ≤ P ∧ P ≤ 3 / 2 := small_poly hu h.near h.lo h.hi

theorem Tail.poly_pos (h : Tail B P s) (hu : tau B ≤ 1 / 32) : 0 < P := by
  have h1 := (h.poly_range hu).1
  have h2 : (0 : Rat) < 1 / 2 := by decide +kernel
  grind

private theorem rounded_range {u t : Rat} (hu : 0 ≤ u) (hu' : u ≤ 1 / 32)
    (lo : 8 / 9 ≤ s) (hi : s ≤ 9 / 8) (h : Near u P s)
    (hl : (1 - 2*u)*P ≤ t) (hr : t ≤ P) : Multiplier u t s := by
  have hp := (small_poly hu' h lo hi).2
  have hmul := Rat.mul_le_mul_of_nonneg_left hp hu
  have h3 : (2 : Rat) * (3 / 2) = 3 := by decide +kernel
  have h4 := congrArg (fun a => a * u) h3
  have h5 : (1/2 : Rat) + 4*(1/32) ≤ 8/9 := by decide +kernel
  have h6 : (3/2 : Rat) ≤ 2 := by decide +kernel
  unfold Near at h
  constructor
  · grind
  · exact Rat.le_trans hr (Rat.le_trans hp h6)
  · unfold Near
    grind

/-- The relative truncation is on the product, not on the multiplier in isolation. -/
theorem Tail.multiplier (h : Tail B P s) (hu : tau B ≤ 1 / 32) (hy : 0 < y)
    (hl : (1 - 2*tau B)*(y*P) ≤ z) (hr : z ≤ y*P) :
    Multiplier (tau B) (z / y) s := by
  apply rounded_range (Rat.le_of_lt (binary_pos B)) hu h.lo h.hi h.near
  · apply Rat.le_of_mul_le_mul_right _ hy
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hy), Rat.mul_assoc, Rat.mul_comm P]
    exact hl
  · apply Rat.le_of_mul_le_mul_right _ hy
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hy), Rat.mul_comm P]
    exact hr

#print axioms Tail.multiplier

end CCV.Defect
