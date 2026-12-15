import CCV.Capacity.Powers

namespace CCV.Capacity

private theorem readout_le_lt {x y z : Rat} (h : x ≤ y) (g : y < z) : x < z :=
  Rat.not_le.mp fun hz => Rat.not_le.mpr g (Rat.le_trans hz h)

private theorem readout_pow_le {x y : Rat} (hx : 0 ≤ x) (h : x ≤ y) (i : Nat) :
    x ^ i ≤ y ^ i := by
  induction i with
  | zero => rw [Rat.pow_zero, Rat.pow_zero]; exact Rat.le_refl
  | succ i ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih hx)
      (Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (Rat.le_trans hx h)))

private theorem readout_pow_lt {x y : Rat} (hx : 0 < x) (h : x < y) {i : Nat}
    (hi : 0 < i) : x ^ i < y ^ i := by
  cases i with
  | zero => exact False.elim (Nat.lt_irrefl _ hi)
  | succ i =>
    rw [Rat.pow_succ, Rat.pow_succ]
    have hy := readout_le_lt (Rat.le_of_lt hx) h
    exact readout_le_lt (Rat.mul_le_mul_of_nonneg_right
      (readout_pow_le (Rat.le_of_lt hx) (Rat.le_of_lt h) i) (Rat.le_of_lt hx))
      (Rat.mul_lt_mul_of_pos_left h (Rat.pow_pos hy))

-- Compare one block of 32, then raise to the positive number of blocks.
private theorem readout_scale {m k : Nat} (hm : 0 < m) (hk : k ≤ 2 ^ (520*m)) :
    (k : Rat) < (9/8 : Rat) ^ (4096*m) := by
  have h := Rat.natCast_le_natCast.mpr (Nat.le_trans hk
    (Nat.pow_le_pow_right (by decide) (show 520*m ≤ 5*(128*m) by omega)))
  rw [Rat.natCast_pow, Rat.natCast_ofNat, ratPow_mul] at h
  rw [show 4096*m = 32*(128*m) by omega, ratPow_mul]
  have h32 : (2 : Rat)^5 < (9/8 : Rat)^32 := by decide +kernel
  exact readout_le_lt h (readout_pow_lt (by decide +kernel) h32 (Nat.mul_pos (by decide) hm))

-- n^3 ≤ m^9 ≤ 2^(9m); the constant prefactor is exactly 2^31.
private theorem readout_nat {m n M : Nat} (hm : 0 < m) (hnm : n ≤ m^3)
    (hM : M = 4096*n^3) : 2^18 * (2*M * 4^(240*m)) ≤ 2^(520*m) := by
  have hn : n^3 ≤ 2^(9*m) := by
    have hm' : m ≤ 2^m := Nat.le_of_lt Nat.lt_two_pow_self
    have h := Nat.pow_le_pow_left (Nat.le_trans hnm (Nat.pow_le_pow_left hm' _)) 3
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm m (3*3)] at h
    exact h
  have hk : 2^18 * (2*M) ≤ 2^(31+9*m) := by
    rw [hM, ← Nat.mul_assoc 2, ← Nat.mul_assoc, Nat.pow_add]
    exact Nat.mul_le_mul_left (2^31) hn
  rw [← Nat.mul_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_right _ hk) ?_
  rw [show 4 = 2^2 by rfl, ← Nat.pow_mul, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- With no charged step, every remaining slot is an initial value. -/
theorem readout_zero {m : Nat} {x : Rat} (hm : 0 < m) (hx : x ≤ 2) :
    (2 : Rat)^18 * x < (9/8 : Rat)^(4096*m) := by
  refine readout_le_lt (Rat.mul_le_mul_of_nonneg_left hx (Rat.pow_nonneg (by decide))) ?_
  have h : 2^18 * 2 ≤ 2^(520*m) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 19 ≤ 520*m by omega)
  simpa only [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat] using readout_scale hm h

/-- Convert the discrete exponent bound into a strict margin at the rational scale. -/
theorem readout {m n M a : Nat} (hm : 0 < m) (hn : 0 < n) (hnm : n ≤ m^3)
    (hM : M = 4096*n^3) (ha : a ≤ 240*M*m) :
    (2 : Rat)^18 * cap M a < (9/8 : Rat)^(4096*m) := by
  have hpos : 0 < M := by rw [hM]; exact Nat.mul_pos (by decide) (Nat.pow_pos hn)
  have hup := pow_upper hpos (by omega)
  have hb : beta M ^ a ≤ (4 : Rat) ^ (240*m) := by
    refine Rat.le_trans (pow_mono ha) ?_
    rw [Nat.mul_comm 240 M, Nat.mul_assoc, ratPow_mul]
    exact readout_pow_le (Rat.le_of_lt (beta_pow_pos M M)) hup _
  have hw := Rat.mul_le_mul_of_nonneg_left hb
    (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (Rat.natCast_nonneg (a := M)))
  refine readout_le_lt (Rat.mul_le_mul_of_nonneg_left hw (Rat.pow_nonneg (by decide))) ?_
  simpa only [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat] using
    readout_scale hm (readout_nat hm hnm hM)

#print axioms readout_zero
#print axioms readout

end CCV.Capacity
