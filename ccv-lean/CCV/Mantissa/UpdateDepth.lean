import CCV.Mantissa.UpdateCost
import CCV.Words.Bounds

namespace CCV.Mantissa
open Words Words.Bits

variable {B W j d : Nat} {n a b k q : Word}

def updateWordsD (B W j : Nat) :=
  let h := rounds (2*max B W)
  1 + h*(2*h+4) + divideDepth (updateWidth B W) + 2*rounds (updateKBits (j+1)) + 6

theorem updateQuot_depth (hn : Shallow B n d) (ha : Shallow W a d) (hb : Shallow W b d) :
    let h := rounds (2*max B W)
    Shallow (B+2) (updateQuot B W n a b) (d + 1 + h*(2*h+4) + divideDepth (updateWidth B W)) := by
  intro h
  let w := max B W
  let t := updateWidth B W
  have ht : 2*w ≤ 2^h := Nat.le_of_lt Nat.lt_log2_self
  have hp := times_full_depth ht (Wire.low_depth w hn) (Wire.low_depth w ha)
  have hu : Shallow t (Wire.push 1 (times h w (Wire.low B n) (Wire.low W a)))
      (d + 1 + h*(2*h+4)) := by
    intro i hi
    unfold t updateWidth at hi
    unfold Wire.push
    split
    · exact hp (i-1) (by unfold w; omega)
    · exact Nat.zero_le _
  have hq := quotient_depth (W := t) (Wire.low_depth (divBits t) hu)
    (Wire.low_depth _ ((Wire.low_depth t hb).mono (by omega)))
  exact fun i hi => hq i (Nat.lt_of_lt_of_le hi (update_widths B W).2.2.1)

theorem updateMant_depth (hq : Shallow (B+2) q d) : Shallow B (updateMant B q) (d+6) := by
  have lo := Wire.choose_depth (hq B (by omega)) (Wire.drop_depth 1 hq) hq
  have hi := Wire.choose_depth (Nat.le_trans (hq (B+1) (by omega)) (Nat.le_add_right d 3))
    ((Wire.drop_depth 2 hq).mono (Nat.le_add_right d 3)) lo
  exact fun i h => hi i (by omega)

theorem updateExp_depth (hq : Shallow (B+2) q d) (hk : Shallow (updateKBits j) k d) :
    Shallow (updateKBits (j+1)) (updateExp B j q k) (d + 2*rounds (updateKBits (j+1)) + 6) := by
  let L := updateKBits (j+1)
  have hl : L ≤ 2^rounds L := Nat.le_of_lt Nat.lt_log2_self
  have hd : Shallow L (updateDelta B q) (d+2) := by
    have hh := hq (B+1) (by omega)
    have hs := hq B (by omega)
    apply Wire.low_depth
    intro i _
    dsimp only
    split
    · simp only [Expr.depth]; omega
    · omega
  exact (shallow_add hl ((Wire.low_depth L hk).mono (Nat.le_add_right d 2)) hd).mono
    (by unfold L; omega)

theorem updateWords_depth (hn : Shallow B n d) (ha : Shallow W a d) (hb : Shallow W b d)
    (hk : Shallow (updateKBits j) k d) :
    let y := updateWords B W j n a b k
    Shallow B y.1 (d + updateWordsD B W j) ∧
      Shallow (updateKBits (j+1)) y.2 (d + updateWordsD B W j) := by
  have hq := updateQuot_depth hn ha hb
  dsimp only [updateWords, updateWordsD]
  exact ⟨(updateMant_depth hq).mono (by omega),
    (updateExp_depth hq (hk.mono (by omega))).mono (by omega)⟩

theorem updateWordsD_cubic (B W j : Nat) :
    updateWordsD B W j ≤ 1656 * rounds (2*updateWidth B W + updateKBits (j+1)) ^ 3 := by
  let t := 2*updateWidth B W + updateKBits (j+1)
  have hr : 0 < rounds t := Nat.succ_pos _
  have h2 := Nat.le_mul_of_pos_right (rounds t) hr
  have h3 : rounds t * rounds t ≤ rounds t ^ 3 := by
    rw [Nat.pow_succ, Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ hr
  have hh := updateRounds_le (show 2*max B W ≤ t by unfold t updateWidth; omega)
  have hs := Nat.mul_le_mul hh (show 2*rounds (2*max B W)+4 ≤ 6*rounds t by omega)
  rw [Nat.mul_left_comm (rounds t) 6] at hs
  have hd := updateRounds_le (show updateWidth B W ≤ t by unfold t; omega)
  have hq := Nat.le_trans (nearestDepth_le (updateWidth B W))
    (Nat.mul_le_mul_left 1641 (Nat.pow_le_pow_left hd 3))
  have he := updateRounds_le (show updateKBits (j+1) ≤ t by unfold t; omega)
  unfold nearestDepth at hq
  change updateWordsD B W j ≤ 1656 * rounds t ^ 3
  dsimp only [updateWordsD]
  omega

#print axioms updateWords_depth
#print axioms updateWordsD_cubic

end CCV.Mantissa
