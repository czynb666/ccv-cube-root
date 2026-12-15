import CCV.MixedBoot.Base
import CCV.MixedSchedule.Bounds

namespace CCV.MixedBoot

open Sharing MixedSchedule
open MixedInput (inputs)
open Replay (sizeBits)

variable {P : Nat}

private theorem bits_min (m N : Nat) (hp : 0 < P) : 3 ≤ sizeBits (inputs m P N) := by
  have ht : N+5 ≤ inputs m P N := Nat.le_trans (Nat.le_mul_of_pos_right _ hp)
    (MixedInput.tape_bound m P N)
  have h : inputs m P N + 2 < 2^sizeBits (inputs m P N) := Nat.lt_log2_self
  apply Nat.le_of_not_lt
  intro he
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show sizeBits (inputs m P N) ≤ 2 by omega)
  omega

/-- Only nonempty tapes instantiate the two short fields. -/
theorem shortWidth_log (m N : Nat) (hp : 0 < P) :
    shortWidth P N ≤ 26 * sizeBits (inputs m P N) := by
  have := (Bounds.nonempty m N hp).2.2.ellLog
  have := bits_min m N hp
  unfold shortWidth
  omega

theorem fieldDepth_log (m N : Nat) (hp : 0 < P) :
    Boot.fieldDepth m P N + 1 ≤ 101 * sizeBits (inputs m P N) := by
  have hr := MixedInput.rounds_le m P N
  rw [MixedInput.rounds, ite_eq_right (Nat.ne_of_gt hp)] at hr
  have := bits_min m N hp
  unfold Boot.fieldDepth MixedInput.short
  omega

theorem field_slots (m N : Nat) (hp : 0 < P) :
    slots (Boot.fieldDepth m P N) ≤ (inputs m P N + 2)^(2*101) := by
  let T := inputs m P N
  have h : 2^sizeBits T ≤ (T+2)^2 := by
    rw [sizeBits, Nat.pow_succ, Nat.pow_two]
    exact Nat.mul_le_mul (Nat.log2_self_le (by omega)) (by omega)
  refine Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans
    (Nat.pow_le_pow_right (by decide) (fieldDepth_log m N hp)) ?_)
  rw [Nat.mul_comm 101, Nat.pow_mul, Nat.pow_mul]
  exact Nat.pow_le_pow_left h 101

/-- First bound the shared back end at an arbitrary word width, then
    compose that one exponent with the nonempty tape's width bound. -/
theorem polynomial : ∃ e, ∀ m P N,
    inputs m P N + cost m P N ≤ (inputs m P N + 2)^e := by
  have backend : Poly backN := (Poly.const 1).add ((Poly.const 1).add Poly.param.gridCost)
  obtain ⟨k,hk⟩ := backend
  have power (j : Nat) : Poly (fun t => (t+2)^j) := ⟨j, fun _ => Nat.le_refl _⟩
  have logSize : Poly sizeBits := (Poly.param.add (Poly.const 2)).bits.poly
  have field := ((Poly.const 26).mul logSize).mul (power (2*101))
  have lane := field.add (field.add (power (17*k)))
  have bank := ((Poly.const 17).mul Poly.param).mul lane
  obtain ⟨e,he⟩ := Poly.param.add ((Poly.const 1).add bank)
  refine ⟨e, fun m P N => Nat.le_trans (Nat.add_le_add_left ?_ _) (he (inputs m P N))⟩
  rw [cost]
  split
  · exact Nat.le_add_right _ _
  next hz =>
    have hp := Nat.pos_of_ne_zero hz
    obtain ⟨_,hc,hb⟩ := Bounds.nonempty m N hp
    have hf := Nat.mul_le_mul (shortWidth_log m N hp) (field_slots m N hp)
    have hg : backN (width P N) ≤ (inputs m P N + 2)^(17*k) := by
      rw [Nat.pow_mul]
      exact Nat.le_trans (hk _) (Nat.pow_le_pow_left hb.word.poly k)
    exact Nat.le_trans (Nat.mul_le_mul hc (Nat.add_le_add hf (Nat.add_le_add hf hg)))
      (Nat.le_add_left _ 1)

private theorem grid_rounds_log (m N : Nat) (hp : 0 < P) :
    Words.Bits.rounds (2*width P N+1) ≤ 7 * sizeBits (inputs m P N) := by
  have hw := (Bounds.nonempty m N hp).2.2.word.fits (by decide)
  have ht : 2*width P N+1 < 2^(16 + 1*sizeBits (inputs m P N) + 1) := by
    rw [Nat.pow_succ]
    omega
  have := bits_min m N hp
  exact Nat.le_trans ((Nat.log2_lt (by omega)).mpr ht) (by omega)

def depthConst : Nat := 101 + 620 * 7^3

theorem cubic (m P N : Nat) : delay m P N ≤ depthConst * sizeBits (inputs m P N)^3 := by
  rw [delay]
  split
  · exact Nat.zero_le _
  next hz =>
    have hp := Nat.pos_of_ne_zero hz
    have h : sizeBits (inputs m P N) ≤ sizeBits (inputs m P N)^3 := by
      have hpos : 0 < sizeBits (inputs m P N) := Nat.succ_pos _
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right hpos (by decide : 1 ≤ 3)
    rw [laneD, depthConst, Nat.add_mul, Nat.mul_assoc 620, ← Nat.mul_pow]
    exact Nat.add_le_add (Nat.le_trans (fieldDepth_log m N hp) (Nat.mul_le_mul_left _ h))
      (Nat.le_trans (gridTwosD_cubic _) (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (grid_rounds_log m N hp) 3)))

#print axioms shortWidth_log
#print axioms fieldDepth_log
#print axioms field_slots
#print axioms polynomial
#print axioms cubic

end CCV.MixedBoot
