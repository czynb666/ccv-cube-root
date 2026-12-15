import CCV.Mantissa.UpdateSpec
import CCV.Sharing.Costs

namespace CCV.Mantissa
open Words Words.Bits Sharing Replay

/-- Output addresses need no operand addresses or values. -/
def updateRoots (s B W j : Nat) : Bus × Bus :=
  let b := s + 1 + updateQuotN B W
  let h := 2*rounds (updateKBits (j+1)) + 4
  (fun i => root (b + chooseN B + i*slots 3) 3,
   fun i => root (b + updateMantN B + slots 2 + i*slots h) h)

theorem updateB_roots (B W j : Nat) (n a b k : Bus) (s : Nat) :
    (updateB B W j n a b k s).out = updateRoots s B W j := by
  simp only [updateB, seqB, updateQuotB_size, updateMantB_size, pureB]
  rfl

theorem updateN_formula (B W j : Nat) :
    let w := max B W
    let L := updateKBits (j+1)
    updateN B W j = timesN (rounds (2*w)) w + divideN (updateWidth B W) +
      30*B + 8 + addN (rounds L) L := by
  simp only [updateN, updateQuotN, updateMantN, updateExpN, chooseN,
    show slots 3 = 15 from rfl, show slots 2 = 7 from rfl]
  omega

theorem updateD_formula (B W j : Nat) :
    updateD B W j = timesD (rounds (2*max B W)) + divideD (updateWidth B W) +
      2*rounds (updateKBits (j+1)) + 8 := by
  unfold updateD updateQuotD updateMantD chooseD updateExpD addD
  omega

theorem update_widths (B W : Nat) :
    let T := updateWidth B W
    B+W ≤ 2*max B W ∧ 2*max B W ≤ 2*divBits T ∧ B+2 ≤ divBits T ∧
      2*divBits T ≤ 10*(T*T) ∧ 2*divBits T ≤ 2^height T := by
  intro T
  have hi := divBits_gt T
  have h : 0 < T := Nat.succ_pos _
  have hd := divBits_le h
  have ht : T = B+W+1 := rfl
  exact ⟨by omega, by omega, by omega, by omega, room T⟩

theorem updateN_poly {B W j : Nat → Nat} (hB : Poly B) (hW : Poly W) (hj : Poly j) :
    Poly (fun i => updateN (B i) (W i) (j i)) := by
  have hw : Poly (fun i => max (B i) (W i)) := (hB.add hW).of_le (by intro i; omega)
  have ht := (hB.add hW).add (Poly.const 1)
  have hl := (hj.add (Poly.const 1)).twice.bits.poly
  have hq := (hw.product hw.twice.bits hw.twice.bits).add ht.division
  have he := (Poly.const (slots 2)).add (hl.adder hl.bits)
  exact (Poly.const 1).add (hq.add ((hB.selects.add hB.selects).add he))

theorem updateDag_poly {B W j : Nat → Nat} {D : Nat → Dag} (hB : Poly B) (hW : Poly W)
    (hj : Poly j) (hD : Poly (fun i => (D i).size)) (n a b k : Nat → Bus) :
    Poly (fun i => (compile (D i) (updateB (B i) (W i) (j i) (n i) (a i) (b i) (k i))).size) := by
  simp only [compile, extend_size, updateB_size]
  exact hD.add (updateN_poly hB hW hj)

theorem updateRounds_le {a b : Nat} (h : a ≤ b) : rounds a ≤ rounds b := by
  by_cases hz : a = 0
  · subst a; exact Nat.succ_le_succ (Nat.zero_le _)
  exact Nat.succ_le_succ (Nat.le_of_lt_succ ((Nat.log2_lt hz).mpr
    (Nat.lt_of_le_of_lt h Nat.lt_log2_self)))

theorem updateD_cubic_of_le {B W j t : Nat} (hm : 2*max B W ≤ t)
    (hd : updateWidth B W ≤ t) (he : updateKBits (j+1) ≤ t) :
    updateD B W j ≤ 594 * rounds t ^ 3 := by
  have hr : 0 < rounds t := Nat.succ_pos _
  have h2 := Nat.le_mul_of_pos_right (rounds t) hr
  have h3 : rounds t * rounds t ≤ rounds t ^ 3 := by
    rw [Nat.pow_succ, Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ hr
  have hh := updateRounds_le hm
  have hs := Nat.mul_le_mul hh (show 2*rounds (2*max B W)+5 ≤ 7*rounds t by omega)
  rw [Nat.mul_left_comm (rounds t) 7] at hs
  have hq := Nat.le_trans (divideD_cubic (updateWidth B W))
    (Nat.mul_le_mul_left 576 (Nat.pow_le_pow_left (updateRounds_le hd) 3))
  have hk := updateRounds_le he
  rw [updateD_formula]
  unfold timesD mulWordD shiftedPartialD sumTreeD addD
  omega

theorem updateD_cubic (B W j : Nat) :
    updateD B W j ≤ 594 * rounds (2*updateWidth B W + updateKBits (j+1)) ^ 3 := by
  apply updateD_cubic_of_le <;> unfold updateWidth <;> omega

theorem updateD_polylog {B W j : Nat → Nat} (hB : Poly B) (hW : Poly W) (hj : Poly j) :
    ∃ c, ∀ i, updateD (B i) (W i) (j i) ≤ c * sizeBits i ^ 3 := by
  have ht := ((hB.add hW).add (Poly.const 1)).twice
  have hl := (hj.add (Poly.const 1)).twice.bits.poly
  obtain ⟨k,hk⟩ := (ht.add hl).bits.bits
  refine ⟨594*k^3, fun i => Nat.le_trans (updateD_cubic _ _ _) ?_⟩
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hk i) _)

#print axioms updateB_roots
#print axioms updateN_formula
#print axioms updateD_formula
#print axioms update_widths
#print axioms updateN_poly
#print axioms updateDag_poly
#print axioms updateD_cubic
#print axioms updateD_polylog

end CCV.Mantissa
