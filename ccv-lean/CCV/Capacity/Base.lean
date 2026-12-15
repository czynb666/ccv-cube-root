import Init

namespace CCV.Capacity

def beta (M : Nat) : Rat := 1 + 1 / (M : Rat)

def cap (M a : Nat) : Rat := 2 * (M : Rat) * beta M ^ a

def Fits (M t s c : Nat) : Prop := beta M ^ (t+c) ≤ beta M ^ t + (s : Rat)

instance (M t s c : Nat) : Decidable (Fits M t s c) := by unfold Fits; infer_instance

theorem beta_ge_one (M : Nat) : (1 : Rat) ≤ beta M := by
  by_cases hM : M = 0
  · subst M; decide +kernel
  unfold beta
  rw [Rat.div_def, Rat.one_mul]
  simpa only [Rat.add_zero] using
    (Rat.add_le_add_left (c := 1)).mpr
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hM))))

theorem beta_pos (M : Nat) : (0 : Rat) < beta M := by
  exact Rat.not_le.mp fun h => (by decide : ¬ (1 : Rat) ≤ 0) (Rat.le_trans (beta_ge_one M) h)

theorem beta_pow_pos (M a : Nat) : (0 : Rat) < beta M ^ a := by
  induction a with
  | zero => rw [Rat.pow_zero]; decide
  | succ i ih => rw [Rat.pow_succ]; exact Rat.mul_pos ih (beta_pos M)

theorem pow_mono {M a b : Nat} (h : a ≤ b) : beta M ^ a ≤ beta M ^ b := by
  induction h with
  | refl => exact Rat.le_refl
  | @step b _ ih =>
    rw [Rat.pow_succ]
    apply Rat.le_trans ih
    simpa only [Rat.mul_one] using
      Rat.mul_le_mul_of_nonneg_left (beta_ge_one M) (Rat.le_of_lt (beta_pow_pos M b))

theorem cap_pos {M : Nat} (hM : 0 < M) (a : Nat) : (0 : Rat) < cap M a := by
  have hm : (0 : Rat) < M := Rat.natCast_pos.mpr hM
  exact Rat.mul_pos (Rat.mul_pos (by decide) hm) (beta_pow_pos M a)

theorem ratPow_add (x : Rat) (a b : Nat) : x ^ (a + b) = x ^ a * x ^ b := by
  induction b with
  | zero => rw [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
  | succ b ih => rw [Nat.add_succ, Rat.pow_succ, ih, Rat.pow_succ, Rat.mul_assoc]

theorem ratPow_mul (x : Rat) (a b : Nat) : x ^ (a * b) = (x ^ a) ^ b := by
  induction b with
  | zero => rw [Nat.mul_zero, Rat.pow_zero, Rat.pow_zero]
  | succ b ih => rw [Nat.mul_succ, ratPow_add, ih, Rat.pow_succ]

end CCV.Capacity
