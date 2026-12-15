import CCV.Defect.Trunc

namespace CCV.Mantissa
open Defect

variable {B n a b q r : Nat}

/-- Doubling before division preserves the low endpoint at a multiplier of 1/2. -/
theorem normQuot_bounds (hn : 2^(B-1) ≤ n) (hn' : n < 2^B) (hb : 0 < b)
    (ht₀ : 1/2 ≤ (a : Rat)/b) (ht₁ : (a : Rat)/b ≤ 2) :
    2^(B-1) ≤ 2*n*a/b ∧ 2*n*a/b < 2^(B+2) := by
  have bp := Rat.natCast_pos.mpr hb
  have lo : b ≤ a*2 := by
    have h := Rat.mul_le_mul_of_nonneg_right ht₀ (Rat.le_of_lt bp)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt bp)] at h
    have h' := Rat.mul_le_mul_of_nonneg_right h (by decide : (0 : Rat) ≤ 2)
    rw [Rat.mul_assoc, Rat.mul_comm (b : Rat), ← Rat.mul_assoc,
      Rat.div_mul_cancel (by decide), Rat.one_mul] at h'
    rwa [← Rat.natCast_le_natCast, Rat.natCast_mul, Rat.natCast_ofNat]
  have hi : a ≤ 2*b := by
    have h := Rat.mul_le_mul_of_nonneg_right ht₁ (Rat.le_of_lt bp)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt bp)] at h
    rwa [← Rat.natCast_le_natCast, Rat.natCast_mul, Rat.natCast_ofNat]
  constructor
  · apply (Nat.le_div_iff_mul_le hb).mpr
    calc
      2^(B-1)*b ≤ n*(a*2) := Nat.mul_le_mul hn lo
      _ = 2*n*a := by ac_rfl
  · apply (Nat.div_lt_iff_lt_mul hb).mpr
    calc
      2*n*a ≤ 2*n*(2*b) := Nat.mul_le_mul_left _ hi
      _ = n*2^2*b := by rw [Nat.pow_two]; ac_rfl
      _ < 2^B*2^2*b := Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_right hn' (Nat.two_pow_pos 2)) hb
      _ = 2^(B+2)*b := by rw [Nat.pow_add]

theorem normShift_bounds (hlo : 2^(B-1+r) ≤ q) (hhi : q < 2^(B+r)) :
    2^(B-1) ≤ q/2^r ∧ q/2^r < 2^B := by
  rw [Nat.pow_add] at hlo hhi
  exact ⟨(Nat.le_div_iff_mul_le (Nat.two_pow_pos r)).mpr hlo,
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r)).mpr hhi⟩

private theorem norm_mul_le {u : Rat} (hu : 0 < u) (x y : Rat) :
    x ≤ y ↔ x*u ≤ y*u :=
  ⟨fun h => Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hu),
    fun h => Rat.le_of_mul_le_mul_right h hu⟩

variable {x t : Rat} {e : Int}

/-- Clear `b` and use the common unit at `e-1` to compare the two grids. -/
private theorem norm_test (hb : 0 < b)
    (hx : x = (n : Rat) * (sigPow e / (2 : Rat)^(B-1))) (ht : t = (a : Rat)/b)
    (r k : Nat) :
    k ≤ 2*n*a/b/2^r ↔ (k : Rat) * (sigPow (e + (r : Int) - 1) / (2 : Rat)^(B-1)) ≤ x*t := by
  let u := sigPow (e-1) / (2 : Rat)^(B-1)
  have hu : 0 < u := by
    unfold u
    rw [Rat.div_def]
    exact Rat.mul_pos (sigPow_pos _) (Rat.inv_pos.mpr (Rat.pow_pos (by decide)))
  have bp := Rat.natCast_pos.mpr hb
  have left : (k : Rat) * (sigPow (e + (r : Int) - 1) / (2 : Rat)^(B-1)) * b =
      ((k*2^r*b : Nat) : Rat) * u := by
    rw [show e + (r : Int) - 1 = e-1 + (r : Int) by omega, sigPow_add, sigPow_nat,
      Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat]
    simp only [u, Rat.div_def]
    grind
  have right : x*t*b = ((2*n*a : Nat) : Rat) * u := by
    rw [Rat.mul_assoc, ht, Rat.div_mul_cancel (Rat.ne_of_gt bp), hx,
      show sigPow e = sigPow (e-1) * 2 by rw [← sigPow_succ, Int.sub_add_cancel],
      Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_ofNat]
    simp only [u, Rat.div_def]
    grind
  rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos r), Nat.le_div_iff_mul_le hb,
    ← Rat.natCast_le_natCast, norm_mul_le hu _ _, norm_mul_le bp _ (x*t), left, right]

private theorem norm_eq_of_tests {y : Rat} {m : Nat} {d : Int} (hB : 1 ≤ B)
    (hlo : 2^(B-1) ≤ m) (hhi : m < 2^B)
    (test : ∀ k : Nat, k ≤ m ↔ (k : Rat) * (sigPow d / (2 : Rat)^(B-1)) ≤ y) :
    truncSig B y = (m : Rat) * (sigPow d / (2 : Rat)^(B-1)) := by
  have low := (test _).mp hlo
  rw [Rat.natCast_pow, Rat.natCast_ofNat, Rat.mul_comm,
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (by decide)))] at low
  have hy : 0 < y := Rat.not_le.mp fun h => Rat.not_le.mpr (sigPow_pos _) (Rat.le_trans low h)
  have high : ¬ sigPow (d+1) ≤ y := by
    intro h
    apply Nat.not_le.mpr hhi
    apply (test _).mpr
    rw [Rat.natCast_pow, Rat.natCast_ofNat,
      show (2 : Rat)^B = (2 : Rat)^(B-1)*2 by rw [← Rat.pow_succ, Nat.sub_add_cancel hB],
      Rat.mul_comm, ← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (by decide))),
      ← sigPow_succ]
    exact h
  have he : sigExp y = d := by
    have := (sigExp_ge_iff hy _).mpr low
    rw [← sigExp_ge_iff hy] at high
    omega
  have eq (k : Nat) : k ≤ sigMant B y ↔ k ≤ m := by
    rw [sigMant_ge_iff B hy, sigUnit, he, test]
  have hm := Nat.le_antisymm ((eq _).mp (Nat.le_refl _)) ((eq _).mpr (Nat.le_refl _))
  rw [truncSig_eq, hm, he]

/-- Any shift certified by the quotient window gives the exact chopped product. -/
theorem norm_truncSig (hB : 1 ≤ B) (hb : 0 < b)
    (hx : x = (n : Rat) * (sigPow e / (2 : Rat)^(B-1))) (ht : t = (a : Rat)/b)
    (hlo : 2^(B-1+r) ≤ 2*n*a/b) (hhi : 2*n*a/b < 2^(B+r)) :
    truncSig B (x*t) = ((2*n*a/b/2^r : Nat) : Rat) *
      (sigPow (e + (r : Int) - 1) / (2 : Rat)^(B-1)) := by
  obtain ⟨lo, hi⟩ := normShift_bounds hlo hhi
  exact norm_eq_of_tests hB lo hi (norm_test hb hx ht r)

#print axioms normQuot_bounds
#print axioms normShift_bounds
#print axioms norm_truncSig

end CCV.Mantissa
