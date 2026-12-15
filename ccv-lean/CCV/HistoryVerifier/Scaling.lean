import CCV.HistoryVerifier.General

namespace CCV.HistoryVerifier
open Replay

def task (M : Machine) (g : Gen) (x : List Bool) (k p U : Nat) (d : Device) : Instance :=
  ⟨M, g, d, x, x.length^k, p, U⟩

theorem clock_ge {k : Nat} (hk : 1 ≤ k) (n : Nat) : n ≤ n^k := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => simpa only [Nat.pow_one] using Nat.pow_le_pow_right (Nat.succ_pos n) hk

theorem log_mul (n m : Nat) : sizeBits (n*m) ≤ sizeBits n + sizeBits m := by
  apply (Nat.log2_lt (show n*m+2 ≠ 0 by omega)).mpr
  rw [Nat.pow_add]
  have lt : n*m+2 < (n+2)*(m+2) := by rw [Nat.add_mul, Nat.mul_add]; omega
  exact Nat.lt_of_lt_of_le lt (Nat.mul_le_mul (Nat.le_of_lt Nat.lt_log2_self)
    (Nat.le_of_lt Nat.lt_log2_self))

theorem log_linear {n c T : Nat} (h : n ≤ c*(T+1)) :
    sizeBits n ≤ (sizeBits c + 3) * sizeBits T := by
  have h₁ := Nat.le_trans (log_mono h) (log_mul c (T+1))
  have h₂ := log_add T 1
  have h₃ : sizeBits 1 = 2 := by decide
  have h₄ := Nat.le_mul_of_pos_right (sizeBits c + 2) (show 0 < sizeBits T from Nat.succ_pos _)
  rw [Nat.add_mul] at h₄ ⊢
  omega

theorem blocks_linear {n c T : Nat} (h : n ≤ c*(T+1)) :
    Capacity.blocks n ≤ (c+1) * Capacity.blocks T := by
  apply Capacity.blocks_le.mpr
  rw [Nat.mul_pow]
  have h₁ : c+1 ≤ (c+1)^3 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (Nat.succ_pos c) (by decide : 1 ≤ 3)
  have h₂ : T+1 ≤ (Capacity.blocks T)^3 := (Capacity.blocks_spec T).1
  exact Nat.lt_of_le_of_lt h (Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self c) (Nat.succ_pos T)) (Nat.mul_le_mul h₁ h₂))

def multiplier (f c h d : Nat) := f * ((c+1) * h^d)

theorem scale_work {n c T L h : Nat} (hn : n ≤ c*(T+1)) (hl : sizeBits L ≤ h*sizeBits T)
    (f d : Nat) : f * (Capacity.blocks n * sizeBits L ^ d) ≤
      multiplier f c h d * (Capacity.blocks T * sizeBits T ^ d) := by
  have b := Nat.mul_le_mul_left f (Nat.mul_le_mul (blocks_linear hn) (Nat.pow_le_pow_left hl d))
  rw [Nat.mul_pow, Nat.mul_mul_mul_comm (c+1)] at b
  rw [multiplier, Nat.mul_assoc f]
  exact b

theorem log_max {x y T h : Nat} (hx : sizeBits x ≤ h*sizeBits T)
    (hy : sizeBits y ≤ h*sizeBits T) : sizeBits (max x y) ≤ h*sizeBits T := by
  cases Nat.le_total x y with
  | inl h => rwa [Nat.max_eq_right h]
  | inr h => rwa [Nat.max_eq_left h]

#print axioms scale_work

end CCV.HistoryVerifier
