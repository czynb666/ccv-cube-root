import CCV.Defect.TruncPower

namespace CCV.Defect

/-- Value of the least retained bit for a normalized `B`-bit significand. -/
def sigUnit (B : Nat) (x : Rat) : Rat := sigPow (sigExp x) / (2 : Rat)^(B-1)

def sigMant (B : Nat) (x : Rat) : Nat := (x / sigUnit B x).floor.toNat

/-- Chop toward zero at `B` significant binary digits on positive inputs. -/
def truncSig (B : Nat) (x : Rat) : Rat := (sigMant B x : Rat) * sigUnit B x

theorem truncSig_eq (B : Nat) (x : Rat) :
    truncSig B x = (sigMant B x : Rat) * (sigPow (sigExp x) / (2 : Rat)^(B-1)) := rfl

variable {B j : Nat} {x : Rat}

theorem sigUnit_pos (B : Nat) (x : Rat) : 0 < sigUnit B x := by
  rw [sigUnit, Rat.div_def]
  exact Rat.mul_pos (sigPow_pos _) (Rat.inv_pos.mpr (Rat.pow_pos (by decide)))

theorem sigUnit_scale (B : Nat) (x : Rat) :
    (2 : Rat)^(B-1) * sigUnit B x = sigPow (sigExp x) := by
  rw [sigUnit, Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (by decide)))]

/-- A comparison with any candidate mantissa reduces to one rational comparison. -/
theorem sigMant_lt_iff (B : Nat) (hx : 0 < x) (k : Nat) :
    sigMant B x < k ↔ x < (k : Rat) * sigUnit B x := by
  have hp : 0 < x / sigUnit B x := by
    rw [Rat.div_def]
    exact Rat.mul_pos hx (Rat.inv_pos.mpr (sigUnit_pos _ _))
  rw [sigMant, sigFloor_lt_iff (Rat.le_of_lt hp), Rat.div_lt_iff (sigUnit_pos _ _)]

theorem sigMant_ge_iff (B : Nat) (hx : 0 < x) (k : Nat) :
    k ≤ sigMant B x ↔ (k : Rat) * sigUnit B x ≤ x := by
  rw [← Nat.not_lt, sigMant_lt_iff B hx, Rat.not_lt]

private theorem pow_pred_mul (hB : 1 ≤ B) : (2 : Rat)^B = (2 : Rat)^(B-1) * 2 := by
  rw [← Rat.pow_succ, Nat.sub_add_cancel hB]

theorem sigMant_bounds (hB : 1 ≤ B) (hx : 0 < x) :
    2^(B-1) ≤ sigMant B x ∧ sigMant B x < 2^B := by
  obtain ⟨lo, hi⟩ := sigExp_spec hx
  constructor
  · rw [sigMant_ge_iff B hx, Rat.natCast_pow, Rat.natCast_ofNat, sigUnit_scale]
    exact lo
  · rw [sigMant_lt_iff B hx, Rat.natCast_pow, Rat.natCast_ofNat, pow_pred_mul hB,
      Rat.mul_assoc, Rat.mul_comm 2, ← Rat.mul_assoc, sigUnit_scale, ← sigPow_succ]
    exact hi

theorem truncSig_cell (B : Nat) (hx : 0 < x) :
    truncSig B x ≤ x ∧ x < truncSig B x + sigUnit B x := by
  refine ⟨(sigMant_ge_iff B hx _).mp (Nat.le_refl _), ?_⟩
  have h := (sigMant_lt_iff B hx _).mp (Nat.lt_succ_self (sigMant B x))
  rw [Nat.succ_eq_add_one, Rat.natCast_add, Rat.add_mul,
    show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul] at h
  exact h

theorem truncSig_window (hB : 1 ≤ B) (hx : 0 < x) :
    sigPow (sigExp x) ≤ truncSig B x ∧ truncSig B x ≤ x := by
  refine ⟨?_, (truncSig_cell B hx).1⟩
  have h := Rat.natCast_le_natCast.mpr (sigMant_bounds hB hx).1
  rw [Rat.natCast_pow, Rat.natCast_ofNat] at h
  rw [← sigUnit_scale B x]
  exact Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (sigUnit_pos _ _))

theorem truncSig_pos (hB : 1 ≤ B) (hx : 0 < x) : 0 < truncSig B x :=
  Rat.not_le.mp fun h => Rat.not_le.mpr (sigPow_pos _) (Rat.le_trans (truncSig_window hB hx).1 h)

theorem truncSig_le (hB : 1 ≤ B) (hx : 0 < x) : truncSig B x ≤ x :=
  (truncSig_window hB hx).2

theorem sigUnit_le (hB : 1 ≤ B) (hx : 0 < x) : sigUnit B x ≤ 2 * tau B * x := by
  rw [sigUnit, tau, pow_pred_mul hB, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.inv_mul_rev,
    ← Rat.mul_assoc, Rat.mul_inv_cancel 2 (by decide), Rat.one_mul, Rat.mul_comm]
  exact Rat.mul_le_mul_of_nonneg_left (sigExp_spec hx).1
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (by decide))))

theorem truncSig_lower_strict (hB : 1 ≤ B) (hx : 0 < x) :
    (1 - 2 * tau B) * x < truncSig B x := by
  have ht := (truncSig_cell B hx).2
  have hu := sigUnit_le hB hx
  grind

theorem truncSig_lower (hB : 1 ≤ B) (hx : 0 < x) :
    (1 - 2 * tau B) * x ≤ truncSig B x := Rat.le_of_lt (truncSig_lower_strict hB hx)

theorem truncSig_spec (hB : 1 ≤ B) (hx : 0 < x) :
    0 < truncSig B x ∧ truncSig B x ≤ x ∧ (1 - 2 * tau B) * x ≤ truncSig B x :=
  ⟨truncSig_pos hB hx, truncSig_le hB hx, truncSig_lower hB hx⟩

theorem sigExp_truncSig (hB : 1 ≤ B) (hx : 0 < x) : sigExp (truncSig B x) = sigExp x := by
  have ht := truncSig_pos hB hx
  obtain ⟨left, right⟩ := truncSig_window hB hx
  exact Int.le_antisymm ((sigExp_ge_iff hx _).mpr (Rat.le_trans (sigExp_spec ht).1 right))
    ((sigExp_ge_iff ht _).mpr left)

theorem truncSig_binary (hB : 1 ≤ B) (lo : tau j ≤ x) (hi : x ≤ (2 : Rat)^j) :
    ∃ (e : Int) (m : Nat), -(j : Int) ≤ e ∧ e ≤ (j : Int) ∧
      2^(B-1) ≤ m ∧ m < 2^B ∧ truncSig B x = (m : Rat) * ((2 : Rat)^e / (2 : Rat)^(B-1)) := by
  obtain ⟨el, eu⟩ := sigExp_bounds lo hi
  rw [← sigPow_neg_nat] at lo
  have hx := Rat.not_le.mp fun h => Rat.not_le.mpr (sigPow_pos _) (Rat.le_trans lo h)
  obtain ⟨ml, mu⟩ := sigMant_bounds hB hx
  exact ⟨sigExp x, sigMant B x, el, eu, ml, mu, truncSig_eq B x⟩

example : truncSig 1 (1/3) = 1/4 := by decide +kernel
example : sigExp (1/3) = -2 ∧ sigMant 3 (1/3) = 5 ∧ truncSig 3 (1/3) = 5/16 := by
  decide +kernel
example : truncSig 3 (15/8) = 7/4 ∧ truncSig 3 2 = 2 := by decide +kernel
example : truncSig 3 (1/8) = 1/8 ∧ truncSig 3 8 = 8 := by decide +kernel

#print axioms truncSig
#print axioms sigMant_bounds
#print axioms truncSig_cell
#print axioms truncSig_pos
#print axioms truncSig_le
#print axioms truncSig_lower
#print axioms truncSig_lower_strict
#print axioms truncSig_spec
#print axioms sigExp_truncSig
#print axioms truncSig_binary

end CCV.Defect
