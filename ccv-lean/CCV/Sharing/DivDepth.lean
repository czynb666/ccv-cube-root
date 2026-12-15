import CCV.Sharing.DivQuotient

namespace CCV.Sharing
open Words Words.Bits

theorem nearestD_formula (W : Nat) :
    nearestD W = rounds W * ladderStepD (height W) + 3 * timesD (height W) +
      14 * height W + 58 + 4 * rounds W := by
  unfold nearestD divideD quotientD divLeadD divBranchD divPickD fixedD approxD ladderD
    repairD adjustD incD addD subD uleD lowD unitD dropD chooseD zeroD
  omega

theorem nearestD_cubic (W : Nat) : nearestD W ≤ 576 * rounds W ^ 3 := by
  have hk : 0 < rounds W := Nat.succ_pos _
  have h2 := Nat.le_mul_of_pos_right (rounds W) hk
  have h3 := Nat.mul_le_mul_left (rounds W) h2
  have hh : height W ≤ 6 * rounds W := by unfold height; omega
  have ha : addD (height W) ≤ 17 * rounds W := by unfold addD; omega
  have hp := Nat.mul_le_mul hh ha
  rw [Nat.mul_mul_mul_comm 6 _ 17] at hp
  have hm : timesD (height W) ≤ 103 * (rounds W * rounds W) := by
    unfold timesD mulWordD shiftedPartialD sumTreeD
    omega
  have hs : ladderStepD (height W) ≤ 121 * (rounds W * rounds W) := by
    unfold ladderStepD unitD
    omega
  have hl := Nat.mul_le_mul_left (rounds W) hs
  rw [Nat.mul_left_comm (rounds W) 121] at hl
  rw [nearestD_formula, Nat.pow_succ, Nat.pow_two, Nat.mul_assoc (rounds W)]
  omega

theorem divideD_cubic (W : Nat) : divideD W ≤ 576 * rounds W ^ 3 :=
  Nat.le_trans (Nat.le_add_right _ _) (nearestD_cubic W)

#print axioms nearestD_formula
#print axioms nearestD_cubic
#print axioms divideD_cubic

end CCV.Sharing
