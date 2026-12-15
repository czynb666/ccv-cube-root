import CCV.MixedBoot.Total
import CCV.MixedBoot.Cost

namespace CCV.MixedBoot.Total

open Sharing MixedSchedule
open Replay (sizeBits)
open MixedInput (inputs)

theorem pool_cost (m N : Nat) {P : Nat} (hp : P ≠ 0) : poolN m P N = cost m P N := by
  rw [poolN, cost, ite_eq_right hp, coords, pad, Nat.max_eq_right (by omega), Nat.mul_comm P 17]

theorem pick_bound (m N : Nat) {P : Nat} (hp : 0 < P) :
    pickN m P N ≤ (inputs m P N+2)^225 := by
  have hb := (Bounds.nonempty m N hp).2.2.bank.poly
  rw [show 225 = 21+(1+1)+2*101 by decide, Nat.pow_add]
  exact Nat.mul_le_mul (Nat.le_trans (Nat.le_add_right _ _) hb) (field_slots m N hp)

theorem polynomial : ∃ e, ∀ m P N, inputs m P N + gates m P N ≤ (inputs m P N+2)^e := by
  obtain ⟨k,hk⟩ := MixedBoot.polynomial
  refine ⟨max k 225 + 1, ?_⟩
  intro m P N
  let T := inputs m P N
  have hs := Nat.le_trans (hk m P N)
    (Nat.pow_le_pow_right (by omega) (Nat.le_max_left k 225))
  have hd := Nat.mul_le_mul_left ((T+2)^max k 225) (by omega : 2 ≤ T+2)
  rw [gates, Nat.pow_succ]
  split
  next he => rw [cost, ite_eq_left he] at hs; unfold T at hd; omega
  next he =>
    have ht := Nat.le_trans (pick_bound m N (Nat.pos_of_ne_zero he))
      (Nat.pow_le_pow_right (by omega) (Nat.le_max_right k 225))
    rw [pool_cost _ _ he]
    unfold T at hd
    omega

theorem cubic (m P N : Nat) : depth m P N ≤ (depthConst+101) * sizeBits (inputs m P N)^3 := by
  rw [depth]
  split
  · exact Nat.zero_le _
  next he =>
    have h := MixedBoot.cubic m P N
    rw [delay, ite_eq_right he] at h
    have ht : sizeBits (inputs m P N) ≤ sizeBits (inputs m P N)^3 := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right
        (show 0 < sizeBits (inputs m P N) from Nat.succ_pos _) (by decide : 1 ≤ 3)
    rw [Nat.add_assoc, Nat.add_mul]
    exact Nat.add_le_add h (Nat.le_trans (fieldDepth_log m N (Nat.pos_of_ne_zero he))
      (Nat.mul_le_mul_left 101 ht))

#print axioms pool_cost
#print axioms pick_bound
#print axioms polynomial
#print axioms cubic

end CCV.MixedBoot.Total
