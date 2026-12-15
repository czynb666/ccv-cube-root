import CCV.Series.DefectBridge
import CCV.Defect.Evaluator

namespace CCV.Mantissa

open Defect

/-- A non-reduced fraction is enough. In particular both words may use a
    common power-of-two denominator across all rows. -/
structure Factor (a b : Nat) (t : Rat) : Prop where
  pos : 0 < b
  eq : t = (a : Rat) / b
  lo : 1/2 ≤ t
  hi : t ≤ 2

def factorWidth (B m : Nat) := Series.outputScale B m + 1

def numerator (G : Net) (m B : Nat) (w : Series.IVec) : Series.IVec :=
  Series.ievaluate B m (Series.layout G) w

variable {p : Nat} {z : Int} {t : Rat}

theorem scaled_factor (he : Series.decode p z = t) (lo : 1/2 ≤ t) (hi : t ≤ 3/2) :
    0 < z ∧ z.toNat < 2^(p+1) ∧ 2^p < 2^(p+1) ∧ Factor z.toNat (2^p) t := by
  have hp : (0 : Rat) < 2^p := Rat.pow_pos (by decide)
  have hz : (z : Rat) = t * (2 : Rat)^p := by
    rw [← he, Series.decode, Rat.div_mul_cancel (Rat.ne_of_gt hp)]
  have hpos : 0 < z := by
    apply Rat.intCast_lt_intCast.mp
    rw [Rat.intCast_zero, hz]
    exact Rat.mul_pos (Rat.not_le.mp fun h =>
      Rat.not_le.mpr (by decide +kernel : (0 : Rat) < 1/2) (Rat.le_trans lo h)) hp
  have hu : t < 2 := Rat.not_le.mp fun h =>
    Rat.not_le.mpr (by decide +kernel : (3/2 : Rat) < 2) (Rat.le_trans h hi)
  have hcast : (z.toNat : Rat) = (z : Rat) := by
    rw [← Rat.intCast_natCast, Int.toNat_of_nonneg (Int.le_of_lt hpos)]
  refine ⟨hpos, ?_, Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _),
    Nat.two_pow_pos p, ?_, lo, Rat.le_of_lt hu⟩
  · rw [← Rat.natCast_lt_natCast, hcast, hz, Rat.natCast_pow, Rat.natCast_ofNat,
      Rat.pow_succ, Rat.mul_comm _ 2]
    exact Rat.mul_lt_mul_of_pos_right hu hp
  · rw [hcast, Rat.natCast_pow, Rat.natCast_ofNat]
    exact he.symm

variable {G : Net} {m B i : Nat} {y : Values}

/-- At the integer evaluator's output scale the numerator is positive and
    strictly less than twice the denominator. No sign bit survives. -/
theorem numerator_spec (hg : Ordered G m) (hy : Positive y m) (hu : tau B ≤ 1/32) (hi : i < m) :
    let q := weights G B y
    let z := numerator G m B (Series.weightCodes B q) i
    let den := 2^Series.outputScale B m
    0 < z ∧ z.toNat < 2^factorWidth B m ∧ den < 2^factorWidth B m ∧
      Factor z.toNat den (taylor G m B q i) := by
  obtain ⟨_, hs⟩ := taylor_pointwise hg B (weights G B y) (fun _ hj => weights_range hg hy B hj)
  obtain ⟨lo, up⟩ := (hs i hi).2.poly_range hu
  exact scaled_factor (Series.integer_taylor hg (Series.stage_quantized G m B y) hi) lo up

/-- Equality of a dyadic value determines the actual signed weight code. -/
theorem encode_eq {B n : Nat} {x : Rat} (h : (n : Rat) / (2 : Rat)^B = x) :
    (n : Int) = Series.encode B x := by
  symm
  apply Series.encode_of_cast
  rw [← h, Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (by decide))), Rat.intCast_natCast]

#print axioms scaled_factor
#print axioms numerator_spec
#print axioms encode_eq

end CCV.Mantissa
