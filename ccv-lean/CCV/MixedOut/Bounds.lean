import CCV.MixedOut.BoundsLocal
import CCV.MixedSchedule.Bounds

namespace CCV.MixedOut

open MixedSchedule Sharing
open MixedInput (inputs)
open Replay (sizeBits)
open Series (rounds rounds_spec)
open MixedSchedule.Readout (work height)

variable {P : Nat}

theorem zero_input {m n : Nat} (h : inputs m P n = 0) :
    totalN P n = 0 ∧ totalD P n = 0 := by
  have := MixedInput.n_le m P n
  rw [show P = 0 by omega]
  exact ⟨totalN_zero n, totalD_zero n⟩

/-- Every field of a nonempty record has room for at least five bits. -/
private theorem fields (m n : Nat) (hp : 0 < P) :
    5*((n+5)*P) ≤ inputs m P n ∧ 25*P ≤ inputs m P n := by
  have hs : 5 ≤ Encoding.Extra.Mixed.size m P n := by
    apply Nat.le_of_not_lt
    intro h
    have := (Encoding.Extra.Mixed.size_bounds m P n).1
    have := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show Encoding.Extra.Mixed.size m P n ≤ 4 by omega)
    omega
  have h : 5*((n+5)*P) ≤ inputs m P n :=
    Nat.le_trans (Nat.mul_le_mul_right _ hs) (Nat.le_add_left _ m)
  refine ⟨h, ?_⟩
  rw [Nat.add_mul n] at h
  omega

/-- Use the stage and logarithm budgets separately: `P` costs at least
    25 bits per record in the external description. -/
theorem height_le (m n : Nat) (hp : 0 < P) :
    height P n ≤ 20 + sizeBits (inputs m P n) := by
  obtain ⟨hlen, _, hb⟩ := Bounds.nonempty m n hp
  have ht : Bounds.Bound (inputs m P n) 20 1 (work P n 8 + n) := by
    have he := hb.ellSize
    have := (fields m n hp).2
    have := Bounds.stages_le P
    have : rounds n ≤ n := (rounds_spec ..).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
    rw [Bounds.Bound, Nat.pow_one] at he ⊢
    unfold work width bits
    omega
  simpa only [height, Nat.one_mul] using ht.rounds_le (Nat.le_add_right (work P n 8 + n) 2)

/-- The fixed exponent is independent of the assignment and both record
    dimensions, including dimensions with no records or no atoms. -/
theorem cost_le (m P n : Nat) : totalN P n ≤ (inputs m P n + 2)^29 := by
  by_cases hz : P = 0
  · rw [hz, totalN_zero]; exact Nat.zero_le _
  have hp := Nat.pos_of_ne_zero hz
  let b := inputs m P n + 2
  let x := (n+5)*P
  obtain ⟨hf, hP⟩ := fields m n hp
  have hb : 27 ≤ b := by unfold b; omega
  have hx : 5*x ≤ b := Nat.le_trans hf (Nat.le_add_right _ 2)
  have hq : 2^height P n ≤ 2^21 * b := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (height_le m n hp)
    rw [Nat.pow_add, sizeBits, Nat.pow_succ] at h
    have : 2^((inputs m P n + 2).log2) ≤ b := Nat.log2_self_le (by omega)
    omega
  have hc : 2^13 * (2^21)^4 ≤ b^17 * 5^8 := Nat.le_trans
    (by decide : 2^13 * (2^21)^4 ≤ 27^17 * 5^8)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb _))
  calc
    totalN P n ≤ 2^13 * (x^8 * (2^height P n)^4) := totalN_scale P n
    _ ≤ 2^13 * (x^8 * (2^21 * b)^4) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _))
    _ = (2^13 * (2^21)^4) * (x^8 * b^4) := by
      rw [Nat.mul_pow (2^21), Nat.mul_left_comm (x^8), Nat.mul_assoc (2^13)]
    _ ≤ (b^17 * 5^8) * (x^8 * b^4) := Nat.mul_le_mul_right _ hc
    _ = b^17 * ((5*x)^8 * b^4) := by
      rw [Nat.mul_pow 5, Nat.mul_assoc (b^17), Nat.mul_assoc (5^8)]
    _ ≤ b^17 * (b^8 * b^4) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx _))
    _ = b^29 := by rw [← Nat.pow_add, ← Nat.pow_add]

/-- The only products of depths come from the two addition trees in a
    layer. Seven parallel-operand layers suffice regardless of arity. -/
theorem depth_le (m P n : Nat) : totalD P n ≤ 500 * sizeBits (inputs m P n)^2 := by
  by_cases hz : P = 0
  · rw [hz, totalD_zero]; exact Nat.zero_le _
  have hp := Nat.pos_of_ne_zero hz
  let s := sizeBits (inputs m P n)
  have hP := (fields m n hp).2
  have hs : 5 ≤ s := Nat.succ_le_succ ((Nat.le_log2 (by omega)).mpr
    (show 2^4 ≤ inputs m P n + 2 by omega))
  have hs2 : 5*s ≤ s^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ hs
  have hl : inputs m P n + 2 < 2^s := Nat.lt_log2_self
  have hlen := (Bounds.nonempty m n hp).1
  have hr : rounds n ≤ s := (rounds_spec ..).mpr (by omega)
  have ht : rounds (17*P) ≤ s := (rounds_spec ..).mpr (by omega)
  have hh : height P n ≤ 20+s := height_le m n hp
  have htree := Nat.mul_le_mul (show height P n + rounds n ≤ 6*s by omega)
    (show 2*height P n + 5 ≤ 11*s by omega)
  rw [Nat.mul_mul_mul_comm 6, ← Nat.pow_two, Nat.add_mul] at htree
  change totalD P n ≤ 500*s^2
  rw [totalD, ite_eq_right hz]
  simp only [Route.height, checksD, cmpD, wordD, layerD, sleD, rowD, rowH, timesD,
    mulWordD, shiftedPartialD, sumWideD, sumTreeD, addD, subD]
  omega

theorem cost_bound : ∃ e, ∀ m P n, totalN P n ≤ (inputs m P n + 2)^e :=
  ⟨29, cost_le⟩

theorem depth_bound : ∃ c, ∀ m P n, totalD P n ≤ c * sizeBits (inputs m P n)^2 :=
  ⟨500, depth_le⟩

#print axioms zero_input
#print axioms height_le
#print axioms cost_le
#print axioms depth_le
#print axioms cost_bound
#print axioms depth_bound

end CCV.MixedOut
