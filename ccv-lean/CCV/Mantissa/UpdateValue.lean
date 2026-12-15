import CCV.Mantissa.UpdateDefs

namespace CCV.Mantissa
open Words Words.Bits Sharing

variable {B W j : Nat} {n a b k : Word}

theorem updateShift_le (B q : Nat) : updateShift B q ≤ 2 := by
  unfold updateShift
  split
  · exact Nat.le_refl _
  · split <;> decide

theorem updateShift_upper {q : Nat} (hq : q < 2^(B+2)) : q < 2^(B + updateShift B q) := by
  unfold updateShift
  split
  · exact hq
  · split <;> exact Nat.lt_of_not_le ‹_›

theorem updateShift_window {q : Nat} (hB : 1 ≤ B) (hl : 2^(B-1) ≤ q) (hu : q < 2^(B+2)) :
    2^(B-1 + updateShift B q) ≤ q ∧ q < 2^(B + updateShift B q) := by
  refine ⟨?_, updateShift_upper hu⟩
  unfold updateShift
  split
  · rw [show B-1+2 = B+1 by omega]; assumption
  · split
    · rw [show B-1+1 = B by omega]; assumption
    · exact hl

theorem updateKBits_mono (j : Nat) : updateKBits j ≤ updateKBits (j+1) := by
  by_cases h : 2*j = 0
  · simp [updateKBits, h]
  exact Nat.succ_le_succ (Nat.le_of_lt_succ ((Nat.log2_lt h).mpr
    (Nat.lt_of_le_of_lt (by omega : 2*j ≤ 2*(j+1)) Nat.lt_log2_self)))

theorem updateExp_fit {k : Nat} (hk : k ≤ 2*j) (B q : Nat) :
    k + updateShift B q ≤ 2*(j+1) ∧ k + updateShift B q < 2^updateKBits (j+1) := by
  have h := updateShift_le B q
  have he : k + updateShift B q ≤ 2*(j+1) := by omega
  exact ⟨he, Nat.lt_of_le_of_lt he Nat.lt_log2_self⟩

theorem updateProd_lt (ρ : Env) (B W : Nat) (n a : Word) :
    val ρ B n * val ρ W a < 2^(B+W) := by
  rw [Nat.pow_add]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt (val_lt ρ W a)))
    (Nat.mul_lt_mul_of_pos_right (val_lt ρ B n) (Nat.two_pow_pos _))

/-- Only the `B+W` low bits of the double-width product enter the numerator. -/
theorem updateNumerator_val (ρ : Env) (B W : Nat) (n a : Word) :
    val ρ (updateWidth B W) (Wire.push 1
      (times (rounds (2*max B W)) (max B W) (Wire.low B n) (Wire.low W a))) =
      2 * val ρ B n * val ρ W a := by
  have ht : 2*max B W ≤ 2^rounds (2*max B W) := Nat.le_of_lt Nat.lt_log2_self
  rw [updateWidth, Nat.add_comm (B+W), Wire.push_full,
    Wire.narrow ρ _ (by omega : B+W ≤ 2*max B W), times_full ρ ht,
    Wire.low_val, Wire.low_val, Nat.min_eq_left (Nat.le_max_left B W),
    Nat.min_eq_left (Nat.le_max_right B W), Nat.mod_eq_of_lt (updateProd_lt ρ B W n a),
    Nat.pow_one, Nat.mul_assoc]

theorem updateQuot_val (ρ : Env) (B : Nat) (n a : Word) (hb : 0 < val ρ W b) :
    val ρ (updateWidth B W) (updateQuot B W n a b) = 2*val ρ B n*val ρ W a / val ρ W b := by
  have he : val ρ (updateWidth B W) (Wire.low W b) = val ρ W b := by
    rw [Wire.low_val, Nat.min_eq_left (by unfold updateWidth; omega)]
  rw [updateQuot, divide_val ρ _ (by rwa [he]), he, updateNumerator_val]

theorem updateQuot_read (ρ : Env) (hb : 0 < val ρ W b)
    (hq : 2*val ρ B n*val ρ W a / val ρ W b < 2^(B+2)) :
    val ρ (B+2) (updateQuot B W n a b) = 2*val ρ B n*val ρ W a / val ρ W b := by
  have hp : 0 < W := by cases W <;> simp [val] at *
  rw [Wire.narrow ρ _ (show B+2 ≤ updateWidth B W by unfold updateWidth; omega),
    updateQuot_val ρ B n a hb, Nat.mod_eq_of_lt hq]

theorem updateShift_bits (ρ : Env) (B : Nat) (q : Word) :
    updateShift B (val ρ (B+2) q) =
      if (q (B+1)).eval ρ then 2 else if (q B).eval ρ then 1 else 0 := by
  have h := val_lt ρ B q
  rw [updateShift, val, val, Nat.pow_succ]
  cases (q (B+1)).eval ρ <;> cases (q B).eval ρ <;> simp [Nat.not_le.mpr h] <;> try omega
  all_goals split <;> omega

theorem updateMant_val (ρ : Env) (B : Nat) (q : Word) :
    val ρ B (updateMant B q) = val ρ (B+2) q / 2^updateShift B (val ρ (B+2) q) := by
  have full : val ρ (B+2) (updateMant B q) =
      val ρ (B+2) q / 2^updateShift B (val ρ (B+2) q) := by
    rw [updateMant, Wire.choose_val, Wire.choose_val, Wire.drop_val, Wire.drop_val,
      updateShift_bits]
    cases (q (B+1)).eval ρ <;> cases (q B).eval ρ <;> simp
  rw [Wire.narrow ρ _ (Nat.le_add_right B 2), full]
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
  exact updateShift_upper (val_lt ρ (B+2) q)

theorem updateDelta_val (ρ : Env) (B j : Nat) (q : Word) :
    val ρ (updateKBits (j+1)) (updateDelta B q) = updateShift B (val ρ (B+2) q) := by
  have hl : 2 ≤ updateKBits (j+1) :=
    Nat.succ_le_succ ((Nat.le_log2 (by omega : 2*(j+1) ≠ 0)).mpr (by omega : 2^1 ≤ 2*(j+1)))
  rw [updateDelta, Wire.low_val, Nat.min_eq_left hl, updateShift_bits]
  cases hh : (q (B+1)).eval ρ <;> cases hs : (q B).eval ρ <;> simp [val, Expr.eval, hh, hs]

theorem updateExp_val (ρ : Env) (B : Nat) (q : Word) (hk : val ρ (updateKBits j) k ≤ 2*j) :
    val ρ (updateKBits (j+1)) (updateExp B j q k) =
      val ρ (updateKBits j) k + updateShift B (val ρ (B+2) q) := by
  have hr : updateKBits (j+1) ≤ 2^rounds (updateKBits (j+1)) := Nat.le_of_lt Nat.lt_log2_self
  rw [updateExp, val_add ρ hr, Wire.low_val, Nat.min_eq_left (updateKBits_mono j),
    updateDelta_val, Nat.mod_eq_of_lt (updateExp_fit hk B _).2]

theorem updateWords_val (ρ : Env) (hb : 0 < val ρ W b) (hk : val ρ (updateKBits j) k ≤ 2*j)
    (hq : 2*val ρ B n*val ρ W a / val ρ W b < 2^(B+2)) :
    let u := updateWords B W j n a b k
    let y := updateVal B (val ρ B n) (val ρ W a) (val ρ W b) (val ρ (updateKBits j) k)
    val ρ B u.1 = y.1 ∧ val ρ (updateKBits (j+1)) u.2 = y.2 := by
  dsimp only [updateWords, updateVal]
  rw [updateMant_val, updateExp_val ρ B _ hk, updateQuot_read ρ hb hq]
  exact ⟨rfl, rfl⟩

#print axioms updateShift_window
#print axioms updateExp_fit
#print axioms updateNumerator_val
#print axioms updateQuot_val
#print axioms updateWords_val

end CCV.Mantissa
