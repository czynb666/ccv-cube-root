import CCV.Capacity.Base

namespace CCV.Capacity

variable {M a b t s c : Nat}

theorem cap_mono (h : a ≤ b) : cap M a ≤ cap M b :=
  Rat.mul_le_mul_of_nonneg_left (pow_mono h) (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)

theorem cap_start (hM : 0 < M) : (2 : Rat) ≤ cap M 0 := by
  have hm : (1 : Rat) ≤ M := Rat.natCast_le_natCast.mpr (show 1 ≤ M from hM)
  rw [cap, Rat.pow_zero, Rat.mul_one]
  simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left hm (by decide : (0 : Rat) ≤ 2)

/-- The grid absorbs the full two-unit correction, even at exponent zero. -/
theorem cap_bump (hM : 0 < M) (a : Nat) : cap M a + 2 ≤ cap M (a+1) := by
  have hm : (0 : Rat) < M := Rat.natCast_pos.mpr hM
  have h1 : (1 : Rat) ≤ beta M ^ a := by
    simpa only [Rat.pow_zero] using pow_mono (M := M) (Nat.zero_le a)
  have add : cap M a * (1 / (M : Rat)) = 2 * beta M ^ a := by
    unfold cap
    rw [Rat.div_def, Rat.one_mul, Rat.mul_assoc, Rat.mul_comm (beta M ^ a),
      ← Rat.mul_assoc, Rat.mul_assoc (2 : Rat), Rat.mul_inv_cancel _ (Rat.ne_of_gt hm), Rat.mul_one]
  have h : (2 : Rat) ≤ 2 * beta M ^ a := by
    simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Rat) ≤ 2)
  have e : cap M (a+1) = cap M a * beta M := by rw [cap, cap, Rat.pow_succ, ← Rat.mul_assoc]
  rw [e, show beta M = 1 + 1 / (M : Rat) from rfl, Rat.mul_add, Rat.mul_one, add]
  exact Rat.add_le_add_left.mpr h

theorem Fits.weaken {r : Nat} (hf : Fits M t s c) (hs : s ≤ r) : Fits M t r c :=
  Rat.le_trans hf (Rat.add_le_add_left.mpr (Rat.natCast_le_natCast.mpr hs))

theorem fits_zero (M t s : Nat) : Fits M t s 0 := by
  unfold Fits
  simpa only [Nat.add_zero, Rat.add_zero] using
    (Rat.add_le_add_left (c := beta M ^ t)).mpr (Rat.natCast_nonneg (a := s))

private def lastFit (M t s : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if Fits M t s (i+1) then i+1 else lastFit M t s i

def cut (M t s : Nat) := lastFit M t s (2*M)

private theorem lastFit_spec (M t s k : Nat) :
    Fits M t s (lastFit M t s k) ∧ ∀ j ≤ k, Fits M t s j → j ≤ lastFit M t s k := by
  induction k with
  | zero => exact ⟨fits_zero _ _ _, fun _ h _ => h⟩
  | succ k ih =>
    rw [lastFit]
    split
    · exact ⟨by assumption, fun _ h _ => h⟩
    · refine ⟨ih.1, ?_⟩
      intro j hj h
      apply ih.2 j _ h
      have : j ≠ k+1 := by rintro rfl; contradiction
      omega

theorem cut_fits (M t s : Nat) : Fits M t s (cut M t s) := (lastFit_spec M t s (2*M)).1

theorem Fits.lt_limit (hf : Fits M t s c) (hs : s ≤ 5) (hp : (6 : Rat) < beta M ^ (2*M)) :
    c < 2*M := by
  have h1 : (1 : Rat) ≤ beta M ^ t := by
    simpa only [Rat.pow_zero] using pow_mono (M := M) (Nat.zero_le t)
  have h5 : (5 : Rat) ≤ beta M ^ t * 5 := by
    simpa only [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right h1 (by decide : (0 : Rat) ≤ 5)
  have bad := hf.weaken hs
  unfold Fits at bad
  apply Nat.lt_of_not_ge
  intro hc
  have k := Rat.le_trans (pow_mono (M := M) (Nat.add_le_add_left hc t)) bad
  rw [ratPow_add] at k
  have u := Rat.mul_lt_mul_of_pos_left hp (beta_pow_pos M t)
  apply Rat.not_le.mpr u
  apply Rat.le_trans k
  rw [show (6 : Rat) = 1 + 5 by decide +kernel, Rat.mul_add, Rat.mul_one]
  exact Rat.add_le_add_left.mpr h5

theorem cut_greatest_of (hs : s ≤ 5) (hp : (6 : Rat) < beta M ^ (2*M))
    (hf : Fits M t s c) : c ≤ cut M t s :=
  (lastFit_spec M t s (2*M)).2 c (Nat.le_of_lt (hf.lt_limit hs hp)) hf

theorem cut_spec_of (t : Nat) (hs : s ≤ 5) (hp : (6 : Rat) < beta M ^ (2*M)) :
    Fits M t s (cut M t s) ∧ ¬ Fits M t s (cut M t s + 1) ∧ cut M t s < 2*M := by
  have hf := cut_fits M t s
  exact ⟨hf, fun h => Nat.not_succ_le_self _ (cut_greatest_of hs hp h), hf.lt_limit hs hp⟩

#print axioms cap_bump
#print axioms cut_spec_of

end CCV.Capacity
