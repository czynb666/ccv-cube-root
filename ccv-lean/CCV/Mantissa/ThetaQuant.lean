import CCV.Mantissa.ThetaDefs
import CCV.Defect.WeightQuant
import CCV.Defect.WeightUpdate

namespace CCV.Mantissa
open Defect

variable {A D : Nat} {x y s : Rat}

theorem theta_half_aligned (hA : 0 < A) (hD : 0 < D) (hs : 0 < s)
    (ha : (A : Rat) = x*s) (hd : (D : Rat) = y*s) :
    theta (1/2) x y * ((A+D : Nat) : Rat) = (A : Rat) := by
  have hx : 0 < x := (Rat.mul_lt_mul_right hs).mp (by
    rw [Rat.zero_mul, ← ha]; exact Rat.natCast_pos.mpr hA)
  have hy : 0 < y := (Rat.mul_lt_mul_right hs).mp (by
    rw [Rat.zero_mul, ← hd]; exact Rat.natCast_pos.mpr hD)
  have hm : 0 < mix (1/2) x y := mix_pos (by decide +kernel) (by decide +kernel) hx hy
  have half (a : Rat) : 1/2 * a * (2*s) = a*s := by
    rw [← Rat.mul_assoc _ 2 s, Rat.mul_comm ((1 : Rat)/2) a, Rat.mul_assoc a,
      Rat.div_mul_cancel (by decide), Rat.mul_one]
  have he : ((A+D : Nat) : Rat) = mix (1/2) x y * (2*s) := by
    rw [Rat.natCast_add, ha, hd, mix, show (1 : Rat)-1/2 = 1/2 by decide +kernel,
      Rat.add_mul, half, half]
  rw [he, theta, ← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt hm), half, ha]

/-- The same integer threshold test characterizes both floors. -/
private theorem floor_scaled {a b : Nat} {z : Rat} (hb : 0 < b) (hz : z * b = a) :
    z.floor = ((a / b : Nat) : Int) := by
  have test (j : Nat) : (j : Int) ≤ z.floor ↔ j ≤ a / b := by
    rw [Rat.le_floor_iff, Rat.intCast_natCast, Nat.le_div_iff_mul_le hb,
      ← Rat.natCast_le_natCast, Rat.natCast_mul, ← hz]
    exact ⟨fun h => Rat.mul_le_mul_of_nonneg_right h Rat.natCast_nonneg,
      fun h => Rat.le_of_mul_le_mul_right h (Rat.natCast_pos.mpr hb)⟩
  have lo := (test (a / b)).mpr (Nat.le_refl _)
  have hi : ¬ ((a / b + 1 : Nat) : Int) ≤ z.floor := fun h =>
    Nat.not_succ_le_self _ ((test _).mp h)
  omega

theorem thetaQ_floor (B : Nat) (hA : 0 < A) (hD : 0 < D) (hs : 0 < s)
    (ha : (A : Rat) = x*s) (hd : (D : Rat) = y*s) :
    (theta (1/2) x y * (2 : Rat)^B).floor = (thetaQ B A D : Int) := by
  apply floor_scaled (show 0 < A+D by omega)
  rw [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat, Rat.mul_comm _ ((2 : Rat)^B),
    Rat.mul_assoc, theta_half_aligned hA hD hs ha hd, Rat.mul_comm]

theorem thetaQ_quant (B : Nat) (hA : 0 < A) (hD : 0 < D) (hs : 0 < s)
    (ha : (A : Rat) = x*s) (hd : (D : Rat) = y*s) :
    (thetaQ B A D : Rat) / (2 : Rat)^B = quant B (theta (1/2) x y) := by
  rw [quant, thetaQ_floor B hA hD hs ha hd, Rat.intCast_natCast]

#print axioms theta_half_aligned
#print axioms thetaQ_floor
#print axioms thetaQ_quant

end CCV.Mantissa
