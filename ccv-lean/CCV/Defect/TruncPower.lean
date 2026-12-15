import CCV.Defect.Basic

namespace CCV.Defect

/-- Weight of a bit at position `e` relative to the binary point. -/
def sigPow (e : Int) : Rat := (2 : Rat)^e

theorem sigPow_nat (n : Nat) : sigPow (n : Int) = (2 : Rat)^n :=
  Rat.zpow_natCast _ _

theorem sigPow_neg_nat (n : Nat) : sigPow (-(n : Int)) = tau n := by
  rw [sigPow, Rat.zpow_neg, Rat.zpow_natCast, tau, Rat.div_def, Rat.one_mul]

theorem sigPow_add (a b : Int) : sigPow (a + b) = sigPow a * sigPow b :=
  Rat.zpow_add (by decide : (2 : Rat) ≠ 0) a b

theorem sigPow_succ (e : Int) : sigPow (e + 1) = sigPow e * 2 := by
  rw [sigPow_add, show sigPow 1 = 2 by decide +kernel]

theorem sigPow_pos (e : Int) : 0 < sigPow e := by
  cases e with
  | ofNat n =>
    rw [show Int.ofNat n = (n : Int) from rfl, sigPow_nat]
    exact Rat.pow_pos (by decide)
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : Nat) : Int) from rfl,
      sigPow_neg_nat, tau, Rat.div_def, Rat.one_mul]
    exact Rat.inv_pos.mpr (Rat.pow_pos (by decide))

theorem sigPow_lt {a b : Int} (h : a < b) : sigPow a < sigPow b := by
  let n := (b - a).toNat
  have hn : 1 ≤ n := by omega
  have hp : (1 : Rat) < (2 : Rat)^n := by
    simpa only [Rat.natCast_pow, Rat.natCast_ofNat] using
      Rat.natCast_lt_natCast.mpr (Nat.lt_of_le_of_lt hn Nat.lt_two_pow_self)
  rw [show b = a + (n : Int) by omega, sigPow_add, sigPow_nat]
  simpa only [Rat.mul_one] using Rat.mul_lt_mul_of_pos_left hp (sigPow_pos a)

theorem sigPow_mono {a b : Int} (h : a ≤ b) : sigPow a ≤ sigPow b := by
  by_cases eq : a = b
  · rw [eq]; exact Rat.le_refl
  · exact Rat.le_of_lt (sigPow_lt (by omega))

theorem sigFloor_ge_iff {x : Rat} (hx : 0 ≤ x) (k : Nat) :
    k ≤ x.floor.toNat ↔ (k : Rat) ≤ x := by
  have hf : 0 ≤ x.floor := Rat.le_floor_iff.mpr hx
  rw [← Int.ofNat_le, Int.toNat_of_nonneg hf, Rat.le_floor_iff, Rat.intCast_natCast]

theorem sigFloor_lt_iff {x : Rat} (hx : 0 ≤ x) (k : Nat) :
    x.floor.toNat < k ↔ x < (k : Rat) := by
  rw [← Nat.not_le, sigFloor_ge_iff hx, Rat.not_le]

private theorem floorLog_window {x : Rat} (hx : 1 ≤ x) :
    (2 : Rat)^x.floor.toNat.log2 ≤ x ∧ x < (2 : Rat)^(x.floor.toNat.log2 + 1) := by
  have hx0 := Rat.le_trans (by decide : (0 : Rat) ≤ 1) hx
  have hf : 1 ≤ x.floor.toNat := (sigFloor_ge_iff hx0 1).mpr hx
  constructor
  · simpa only [Rat.natCast_pow, Rat.natCast_ofNat] using
      (sigFloor_ge_iff hx0 _).mp (Nat.log2_self_le (Nat.ne_of_gt hf))
  · simpa only [Rat.natCast_pow, Rat.natCast_ofNat] using
      (sigFloor_lt_iff hx0 _).mp Nat.lt_log2_self

private theorem denShift_one {x : Rat} (hx : 0 < x) :
    1 ≤ x * (2 : Rat)^(x.den.log2 + 1) := by
  have hd := Rat.natCast_pos.mpr x.den_pos
  have eq : x * (x.den : Rat) = (x.num : Rat) := by
    have e := Rat.num_divInt_den x
    rw [Rat.divInt_eq_div, Rat.intCast_natCast] at e
    exact (congrArg (· * (x.den : Rat)) e.symm).trans
      (Rat.div_mul_cancel (Rat.ne_of_gt hd))
  have hn : 0 < (x.num : Rat) := eq ▸ Rat.mul_pos hx hd
  have hn' : 0 < x.num := Rat.intCast_lt_intCast.mp hn
  have hd' : (x.den : Rat) ≤ (2 : Rat)^(x.den.log2 + 1) := by
    simpa only [Rat.natCast_pow, Rat.natCast_ofNat] using
      Rat.natCast_le_natCast.mpr (Nat.le_of_lt (Nat.lt_log2_self (n := x.den)))
  refine Rat.le_trans ?_ (Rat.mul_le_mul_of_nonneg_left hd' (Rat.le_of_lt hx))
  rw [eq]
  exact Rat.intCast_le_intCast.mpr (show (1 : Int) ≤ x.num by omega)

/-- Shift by the denominator bit length so the leading bit survives flooring. -/
def sigExp (x : Rat) : Int :=
  let r := x.den.log2 + 1
  let z := (x * (2 : Rat)^r).floor.toNat
  (z.log2 : Int) - r

theorem sigExp_spec {x : Rat} (hx : 0 < x) :
    sigPow (sigExp x) ≤ x ∧ x < sigPow (sigExp x + 1) := by
  let r := x.den.log2 + 1
  let n := (x * (2 : Rat)^r).floor.toNat.log2
  have he : sigExp x = (n : Int) - r := rfl
  have hp : 0 < (2 : Rat)^r := Rat.pow_pos (by decide)
  have h : (2 : Rat)^n ≤ x * (2 : Rat)^r ∧ x * (2 : Rat)^r < (2 : Rat)^(n+1) :=
    floorLog_window (denShift_one hx)
  constructor
  · apply Rat.le_of_mul_le_mul_right _ hp
    rw [← sigPow_nat r, ← sigPow_add, show sigExp x + r = (n : Int) by omega,
      sigPow_nat, sigPow_nat]
    exact h.1
  · apply (Rat.mul_lt_mul_right hp).mp
    rw [← sigPow_nat r, ← sigPow_add,
      show sigExp x + 1 + r = ((n + 1 : Nat) : Int) by omega, sigPow_nat, sigPow_nat]
    exact h.2

theorem sigExp_ge_iff (hx : 0 < x) (e : Int) : e ≤ sigExp x ↔ sigPow e ≤ x := by
  obtain ⟨le, lt⟩ := sigExp_spec hx
  refine ⟨fun h => Rat.le_trans (sigPow_mono h) le, fun he => ?_⟩
  have : ¬ sigExp x + 1 ≤ e := fun h => Rat.not_le.mpr lt (Rat.le_trans (sigPow_mono h) he)
  omega

theorem sigExp_bounds {j : Nat} {x : Rat} (lo : tau j ≤ x) (hi : x ≤ (2 : Rat)^j) :
    -(j : Int) ≤ sigExp x ∧ sigExp x ≤ (j : Int) := by
  rw [← sigPow_neg_nat] at lo
  rw [← sigPow_nat] at hi
  have hx := Rat.not_le.mp fun h => Rat.not_le.mpr (sigPow_pos _) (Rat.le_trans lo h)
  refine ⟨(sigExp_ge_iff hx _).mpr lo, ?_⟩
  have : ¬ (j : Int) < sigExp x := fun h =>
    Rat.not_le.mpr (sigPow_lt h) (Rat.le_trans (sigExp_spec hx).1 hi)
  omega

#print axioms sigExp_spec
#print axioms sigExp_bounds

end CCV.Defect
