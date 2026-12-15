import CCV.Variance.Basic

namespace CCV.Variance

/-- The two regimes correspond to a gap below or above A/B. -/
theorem threshold (A B z : Nat) : A^2 * B * z ≤ B^3 * z^3 + A^3 := by
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  rcases Nat.le_total (B*z) A with h | h
  · exact Nat.le_trans (Nat.mul_le_mul_left _ h)
      (by rw [← Nat.pow_succ]; exact Nat.le_add_left _ _)
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2))
      (by rw [← Nat.pow_succ]; exact Nat.le_add_right _ _)

private theorem charge (A B z d : Nat) :
    d*z^1 * (A^2*B) ≤ d*z^3 * B^3 + d*A^3 := by
  calc
    _ = d * (A^2*B*z) := by rw [Nat.pow_one]; ac_rfl
    _ ≤ d * (B^3*z^3 + A^3) := Nat.mul_le_mul_left d (threshold A B z)
    _ = _ := by rw [Nat.mul_add]; ac_rfl

theorem cost_interpolate (H J g : Nat → Nat) (A B k : Nat) :
    cost H J g 1 k * (A^2*B) ≤ cost H J g 3 k * B^3 + sum1 (rise H J) k * A^3 := by
  unfold cost
  induction k with
  | zero => simp [sum1]
  | succ k ih =>
    have h := charge A B (g (k+1)) (rise H J (k+1))
    rw [sum1, sum1, sum1, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    omega

#print axioms cost_interpolate

end CCV.Variance
