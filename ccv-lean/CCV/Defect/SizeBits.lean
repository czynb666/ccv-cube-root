import Init

namespace CCV.Defect

def D (m h : Nat) : Nat := 8 + m + h

def bits (m h : Nat) : Nat := 40 * ((D m h - 1).log2 + 1)

theorem D_ge_eight (m h : Nat) : 8 ≤ D m h := by unfold D; omega

/-- The factor multiplying 40 in `bits` is the least exponent covering `D`,
including when `D` is already a power of two. -/
theorem bits_ceil_spec (m h k : Nat) :
    (D m h - 1).log2 + 1 ≤ k ↔ D m h ≤ 2 ^ k := by
  have := D_ge_eight m h
  change (D m h - 1).log2 < k ↔ _
  rw [Nat.log2_lt (by omega)]
  omega

theorem bits_pos (m h : Nat) : 1 ≤ bits m h := by unfold bits; omega

theorem pow_bits_lower (m h : Nat) : D m h ^ 40 ≤ 2 ^ bits m h := by
  rw [bits, Nat.mul_comm 40, Nat.pow_mul]
  exact Nat.pow_le_pow_left ((bits_ceil_spec m h _).mp (Nat.le_refl _)) _

theorem pow_bits_upper (m h : Nat) : 2 ^ bits m h ≤ (2 * D m h) ^ 40 := by
  have := D_ge_eight m h
  have hd : D m h - 1 ≠ 0 := by omega
  rw [bits, Nat.mul_comm 40, Nat.pow_mul, Nat.pow_succ 2, Nat.mul_comm 2 (D m h)]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right 2
    (Nat.le_trans (Nat.log2_self_le hd) (Nat.sub_le _ _))) _

/-- Clear the dyadic and inverse-square denominators before moving to `Rat`. -/
theorem bits_budget_nat {m h j : Nat} (hj : j ≤ D m h ^ 2) :
    36 * (j * D m h ^ 2) < 2 ^ bits m h := by
  have hd := D_ge_eight m h
  have hp : 0 < D m h := by omega
  have h36 : 36 < D m h ^ 2 :=
    Nat.lt_of_lt_of_le (by decide : 36 < 8 ^ 2) (Nat.pow_le_pow_left hd _)
  calc
    _ ≤ 36 * (D m h ^ 2 * D m h ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hj)
    _ < D m h ^ 2 * (D m h ^ 2 * D m h ^ 2) :=
      Nat.mul_lt_mul_of_pos_right h36 (Nat.mul_pos (Nat.pow_pos hp) (Nat.pow_pos hp))
    _ = D m h ^ 6 := by rw [← Nat.pow_add, ← Nat.pow_add]
    _ ≤ D m h ^ 40 := Nat.pow_le_pow_right hp (by decide)
    _ ≤ 2 ^ bits m h := pow_bits_lower m h

#print axioms D_ge_eight
#print axioms bits_ceil_spec
#print axioms bits_pos
#print axioms pow_bits_lower
#print axioms pow_bits_upper
#print axioms bits_budget_nat

end CCV.Defect
