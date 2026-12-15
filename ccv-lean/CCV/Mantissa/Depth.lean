import CCV.Mantissa.Widths

namespace CCV.Mantissa
open Words Words.Bits Sharing Defect

theorem accumulate_le {n u k : Nat} {f : Nat → Nat} (h : ∀ i, i < k → f i ≤ u) :
    accumulate n f k ≤ n+k*u := by
  induction k with
  | zero => simp [accumulate]
  | succ k ih =>
    rw [accumulate, Nat.succ_mul, ← Nat.add_assoc]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

private theorem cubic (w : Nat) : rounds w ≤ rounds w ^ 3 := by
  have h := Nat.pow_le_pow_right (show 0 < rounds w from Nat.succ_pos _) (show 1 ≤ 3 by decide)
  rwa [Nat.pow_one] at h

theorem roundD_bound {j h : Nat} (hj : j ≤ h) (m B depth : Nat) :
    roundD m B depth j ≤ depth + 1184 * rounds (span m B h) ^ 3 := by
  let t := span m B h
  obtain ⟨ha,hm,hd,he,hk,_⟩ := span_bounds hj m B
  have ht := Nat.le_trans (thetaD_cubic (alignWidth B j) B)
    (Nat.mul_le_mul_left 584 (Nat.pow_le_pow_left (updateRounds_le ha) 3))
  have hu := updateD_cubic_of_le hm hd he
  have hl : expWidth j ≤ rounds t := updateRounds_le hk
  have h1 : 0 < rounds t := Nat.succ_pos _
  have h3 := cubic t
  dsimp only [t] at hl h1 h3
  rw [roundD,weightsD,advanceD,alignD_eq,unitD]
  omega

theorem testD_bound (m B h : Nat) : testD B h ≤ 13 * rounds (span m B h) ^ 3 := by
  obtain ⟨_,_,_,_,hk,ha⟩ := span_bounds (Nat.le_refl h) m B
  have hl : expWidth h ≤ rounds (span m B h) := updateRounds_le hk
  have hw := updateRounds_le ha
  have h1 : 0 < rounds (span m B h) := Nat.succ_pos _
  have h3 := cubic (span m B h)
  rw [testD,alignD_eq,ultD]
  omega

theorem circuitD_bound (m h depth : Nat) :
    let t := span m (bits m h) h
    circuitD m h depth ≤ h*depth + (h+1)*(1184 * rounds t ^ 3) := by
  let B := bits m h
  let t := span m B h
  have hab : bankD m B depth h ≤ 1+h*(depth + 1184 * rounds t ^ 3) :=
    accumulate_le (fun _ hi => roundD_bound (Nat.le_of_lt hi) _ _ _)
  have hr : testD B h ≤ 13 * rounds t ^ 3 := testD_bound m B h
  have h1 : 0 < rounds t ^ 3 := Nat.pow_pos (Nat.succ_pos _)
  rw [Nat.mul_add] at hab
  change bankD m B depth h + testD B h ≤ h*depth + (h+1)*(1184*rounds t^3)
  rw [Nat.succ_mul]
  omega

theorem span_rounds (m h : Nat) :
    rounds (span m (bits m h) h) ≤ 16 * rounds (D m h) := by
  let r := rounds (D m h)
  have hr : 0 < r := Nat.succ_pos _
  have hd : D m h < 2^r := Nat.lt_log2_self
  have h1 := Nat.mul_lt_mul_of_pos_right (show 4300 < 2^13 by decide)
    (Nat.pow_pos (show 0 < D m h from Nat.lt_of_lt_of_le (by decide) (D_ge_eight _ _)) (n := 3))
  have hu : span m (bits m h) h < 2^(16*r) := by
    refine Nat.lt_of_le_of_lt (span_bound m h) (Nat.lt_of_lt_of_le h1 ?_)
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt hd) 3))
    rw [← Nat.pow_mul, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  by_cases hz : span m (bits m h) h = 0
  · rw [hz]
    change 1 ≤ 16*r
    omega
  exact (Nat.log2_lt hz).mpr hu

/-- The term `h*depth` charges every invocation of the external series builder. -/
theorem circuitD_cubic (m h depth : Nat) :
    circuitD m h depth ≤ h*depth + (h+1)*(1184 * (16 * rounds (D m h))^3) := by
  apply Nat.le_trans (circuitD_bound m h depth)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (span_rounds m h) 3))) _

#print axioms roundD_bound
#print axioms testD_bound
#print axioms circuitD_bound
#print axioms circuitD_cubic

end CCV.Mantissa
