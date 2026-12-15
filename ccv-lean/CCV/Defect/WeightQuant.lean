import CCV.Defect.Basic

namespace CCV.Defect

/-- Dyadic rounding down, retaining the endpoint 1. -/
def quant (B : Nat) (w : Rat) : Rat :=
  ((w * (2 : Rat)^B).floor : Rat) / (2 : Rat)^B

theorem quant_eq (B : Nat) (w : Rat) :
    quant B w = tau B * ((w / tau B).floor : Rat) := by
  have e : w / tau B = w * (2 : Rat)^B := by
    rw [tau, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.inv_inv]
  rw [e, quant, tau, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]

theorem quant_window (B : Nat) (w : Rat) :
    quant B w ≤ w ∧ w < quant B w + tau B := by
  have hd : 0 < (2 : Rat)^B := Rat.pow_pos (by decide)
  have hn := Rat.ne_of_gt hd
  constructor
  · apply Rat.le_of_mul_le_mul_right _ hd
    rw [quant, Rat.div_mul_cancel hn]
    exact Rat.floor_le _
  · apply (Rat.mul_lt_mul_right hd).mp
    rw [quant, tau, Rat.add_mul, Rat.div_mul_cancel hn, Rat.div_mul_cancel hn]
    simpa only [Rat.intCast_add, Rat.intCast_one] using Rat.lt_floor_add_one (w * (2 : Rat)^B)

theorem quant_nonneg (B : Nat) {w : Rat} (hw : 0 ≤ w) : 0 ≤ quant B w := by
  have hd : 0 < (2 : Rat)^B := Rat.pow_pos (by decide)
  apply Rat.le_of_mul_le_mul_right _ hd
  rw [Rat.zero_mul, quant, Rat.div_mul_cancel (Rat.ne_of_gt hd)]
  exact Rat.intCast_nonneg.mpr (Rat.le_floor_iff.mpr (Rat.mul_nonneg hw (Rat.le_of_lt hd)))

theorem quant_bounds (B : Nat) {w : Rat} (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    0 ≤ quant B w ∧ quant B w ≤ w ∧ w ≤ 1 ∧ w ≤ quant B w + tau B :=
  ⟨quant_nonneg B hw, (quant_window B w).1, hw1, Rat.le_of_lt (quant_window B w).2⟩

theorem quant_range (B : Nat) {w : Rat} (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    0 ≤ quant B w ∧ quant B w ≤ 1 :=
  ⟨quant_nonneg B hw, Rat.le_trans (quant_window B w).1 hw1⟩

theorem quant_near (B : Nat) (w : Rat) : Near (tau B) (quant B w) w := by
  obtain ⟨lo, hi⟩ := quant_window B w
  unfold Near
  grind

/-- The unreduced numerator is the last successful comparison on the grid. -/
theorem quant_grid (B : Nat) {w : Rat} (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    ∃ k : Nat, k ≤ 2^B ∧ quant B w = (k : Rat) / (2 : Rat)^B ∧
      ∀ j : Nat, j ≤ k ↔ (j : Rat) ≤ w * (2 : Rat)^B := by
  let x := w * (2 : Rat)^B
  have hd : 0 ≤ (2 : Rat)^B := Rat.pow_nonneg (by decide)
  have hf : 0 ≤ x.floor := Rat.le_floor_iff.mpr (Rat.mul_nonneg hw hd)
  refine ⟨x.floor.toNat, ?_, ?_, ?_⟩
  · rw [← Int.ofNat_le, Int.toNat_of_nonneg hf, ← Rat.intCast_le_intCast,
      Rat.intCast_natCast, Rat.natCast_pow, Rat.natCast_ofNat]
    apply Rat.le_trans (Rat.floor_le x)
    simpa only [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right hw1 hd
  · rw [← Rat.intCast_natCast, Int.toNat_of_nonneg hf]
    rfl
  · intro j
    rw [← Int.ofNat_le, Int.toNat_of_nonneg hf, Rat.le_floor_iff, Rat.intCast_natCast]

theorem quant_den_dvd (B : Nat) (w : Rat) : (quant B w).den ∣ 2 ^ B := by
  have e : quant B w = mkRat (w * (2 : Rat)^B).floor (2^B) := by
    rw [← Rat.divInt_ofNat, Rat.divInt_eq_div, Rat.intCast_natCast,
      Rat.natCast_pow, Rat.natCast_ofNat]
    rfl
  rw [e, Rat.den_mkRat, ite_eq_right (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2)))]
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

private theorem num_le_den {q : Rat} (lo : 0 ≤ q) (hi : q ≤ 1) : q.num.natAbs ≤ q.den := by
  have h := Rat.mul_le_mul_of_nonneg_right hi (Rat.natCast_nonneg (a := q.den))
  have e := Rat.num_divInt_den q
  rw [Rat.divInt_eq_div, Rat.intCast_natCast] at e
  have eq : q * (q.den : Rat) = (q.num : Rat) :=
    (congrArg (· * (q.den : Rat)) e.symm).trans
      (Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr q.den_pos)))
  rw [eq, Rat.one_mul, ← Rat.intCast_natCast, Rat.intCast_le_intCast] at h
  have hz := Rat.num_nonneg.mpr lo
  omega

theorem quant_size (B : Nat) {w : Rat} (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    (quant B w).num.natAbs ≤ (quant B w).den ∧ (quant B w).den ≤ 2 ^ B := by
  obtain ⟨lo, hi⟩ := quant_range B hw hw1
  exact ⟨num_le_den lo hi, Nat.le_of_dvd (Nat.pow_pos (by decide)) (quant_den_dvd B w)⟩

/-- Unsigned magnitudes of the canonical numerator and denominator fit in B+1 bits. -/
theorem quant_bits (B : Nat) {w : Rat} (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    (quant B w).num.natAbs < 2 ^ (B+1) ∧ (quant B w).den < 2 ^ (B+1) := by
  obtain ⟨hn, hd⟩ := quant_size B hw hw1
  have h := Nat.lt_of_le_of_lt hd (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self B))
  exact ⟨Nat.lt_of_le_of_lt hn h, h⟩

#print axioms quant_eq
#print axioms quant_window
#print axioms quant_bounds
#print axioms quant_range
#print axioms quant_near
#print axioms quant_grid
#print axioms quant_den_dvd
#print axioms quant_size
#print axioms quant_bits

end CCV.Defect
