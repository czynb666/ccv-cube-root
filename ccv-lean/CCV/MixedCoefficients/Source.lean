import CCV.MixedCoefficients.Arithmetic
import CCV.Slots.Relative

namespace CCV.MixedCoefficients
open CCV.MixedSeries CCV.Slots.Mix

def fscale (j : Nat) : Fraction := ⟨((9^j : Nat) : Int), 8^j⟩

def fsign (t : Nat) := if t % 2 = 0 then fone else fneg fone

def high (j t : Nat) := if t = 0 then fscale j else fzero
def low (j t : Nat) := fmul (finv (fscale j)) (fsign (t+1))

theorem good_scale (j : Nat) : Good (4*j) (fscale j) (scale j) := by
  induction j with
  | zero =>
    rw [scale, Rat.pow_zero]
    exact Good.one _
  | succ j ih =>
    have base : Good 4 (fscale 1) (9/8) :=
      ⟨⟨by decide, by decide +kernel⟩, by decide, by decide⟩
    have step : fscale (j+1) = fmul (fscale j) (fscale 1) := by
      simp only [fscale, fmul, Nat.pow_succ, Int.natCast_mul, Nat.pow_zero, Nat.one_mul]
    rw [Nat.mul_succ, step, scale_succ]
    exact ih.mul base

theorem good_sign (t : Nat) : Good 0 (fsign t) ((-1 : Rat)^t) := by
  induction t with
  | zero => rw [Rat.pow_zero]; exact Good.one _
  | succ t ih =>
    have e : fsign (t+1) = fneg (fsign t) := by
      unfold fsign
      by_cases h : t % 2 = 0
      · rw [ite_eq_left h, ite_eq_right (by omega)]
      · rw [ite_eq_right h, ite_eq_left (by omega)]
        rfl
    rw [e, Rat.pow_succ, show (-1 : Rat)^t * -1 = -((-1 : Rat)^t) by grind]
    exact ih.neg

theorem good_high (j t : Nat) : Good (4*j) (high j t) (if t = 0 then scale j else 0) := by
  unfold high
  split
  · exact good_scale j
  · exact Good.zero _

theorem good_low (j t : Nat) : Good (4*j) (low j t) ((scale j)⁻¹ * (-1)^(t+1)) :=
  (good_scale j).inv.mul (good_sign (t+1))

#print axioms good_high
#print axioms good_low

end CCV.MixedCoefficients
