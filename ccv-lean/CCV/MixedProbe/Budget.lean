import CCV.MixedProbe.Base

namespace CCV.MixedProbe

open Sharing Encoding.Extra.Mixed
open MixedInput (numBits inputs height short)
open Replay (sizeBits)

/-- One complete patch, independently of record contents, predicate and requested row. -/
def cost (m n N : Nat) := slots (height m n N)
def delay (m n N : Nat) := height m n N + 1

theorem numBits_le (m n N : Nat) : numBits n ≤ size m n N + 4 := by
  have hs := (size_bounds m n N).1
  change (17*n+1).log2 < _
  rw [Nat.log2_lt (by omega), Nat.pow_add]
  omega

theorem room (m N : Nat) {n : Nat} (hn : n ≠ 0) :
    0 + (10 * numBits n + 16) + (14 * size m n N + 14) + short m n N +
      size m n N + 12 ≤ height m n N := by
  have := numBits_le m n N
  rw [height, ite_eq_right hn, MixedInput.wide, short]
  omega

theorem empty_cost (m N : Nat) : cost m 0 N = 1 ∧ delay m 0 N = 1 := by
  simp [cost, delay, height, slots]

theorem cost_le_front (m n N : Nat) : cost m n N ≤ MixedInput.cost m n N := by
  have hw : 0 < MixedInput.width n := Nat.mul_pos (by unfold MixedInput.bands; omega)
    (by unfold MixedInput.pitch; omega)
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ hw)
    (Nat.le_mul_of_pos_left _ (by unfold MixedInput.steps; omega))

theorem cost_le (m n N : Nat) : cost m n N ≤ (inputs m n N + 2)^612 :=
  Nat.le_trans (cost_le_front m n N) (Nat.le_trans (Nat.le_add_left _ _)
    (MixedInput.budget_poly m n N))

theorem delay_le (m n N : Nat) : delay m n N ≤ 288 * sizeBits (inputs m n N) := by
  let L := inputs m n N
  have he : 2 ≤ sizeBits L := by
    have hp : L+2 < 2^sizeBits L := Nat.lt_log2_self
    apply Nat.le_of_not_lt
    intro h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show sizeBits L ≤ 1 by omega)
    omega
  unfold L at he
  have h := MixedInput.rounds_le m n N
  exact Nat.le_trans (MixedInput.height_le m n N) (by omega)

theorem resources (m n N : Nat) :
    cost m n N ≤ (inputs m n N + 2)^612 ∧ delay m n N ≤ 288 * sizeBits (inputs m n N) :=
  ⟨cost_le m n N, delay_le m n N⟩

variable {M P A : Nat → Nat}

set_option exponentiation.threshold 640 in
theorem cost_poly (hm : Poly M) (hp : Poly P) (ha : Poly A) :
    Poly (fun l => cost (M l) (P l) (A l)) := by
  have hs := ((((Poly.const 15).add hm).add ((Poly.const 2).mul hp)).add ha).bits
  have hi : Poly (fun l => inputs (M l) (P l) (A l)) :=
    hm.add (hs.poly.mul ((ha.add (Poly.const 5)).mul hp))
  obtain ⟨e, he⟩ := hi.add (Poly.const 2)
  refine ⟨e*612, fun l => Nat.le_trans (cost_le ..) ?_⟩
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (he l) _

theorem delay_short (hm : Poly M) (hp : Poly P) (ha : Poly A) :
    Short (fun l => delay (M l) (P l) (A l)) := by
  apply ((cost_poly hm hp ha).add (Poly.const 1)).of_le
  intro l
  exact Nat.le_of_eq (Nat.sub_add_cancel (Nat.two_pow_pos (delay (M l) (P l) (A l)))).symm

#print axioms room
#print axioms empty_cost
#print axioms resources
#print axioms cost_poly
#print axioms delay_short

end CCV.MixedProbe
