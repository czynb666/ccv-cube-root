import CCV.Pressure.MatrixCore
import CCV.Pressure.Order

namespace CCV.Pressure.Matrix

open Lean.Grind
variable {K : Type} [Field K] {n : Nat}

/-- The Boolean instance of the original inverse-based normalization. -/
def booleanCorrect (R : K) (f : K → K → K) (x y : K) :=
  ((f x y + 1 / R)⁻¹ + (1 - (f 1 1 + 1)⁻¹) / R)⁻¹

def boolean (R : K) : Ops K where
  meet := booleanCorrect R (fun a b => (a⁻¹ + b⁻¹)⁻¹)
  join := booleanCorrect R (fun a b => a + b)

theorem boolean_dim_one (R x y : K) :
    ((ops 1 R).meet (eye 1 x) (eye 1 y)).entry 0 0 = (boolean R).meet x y ∧
    ((ops 1 R).join (eye 1 x) (eye 1 y)).entry 0 0 = (boolean R).join x y := by
  simp only [ops, correct, lc, raw, inv_eye, add_eye, sub_eye, scale_eye, eye_entry,
    boolean, booleanCorrect, Field.div_eq_mul_inv, CommSemiring.mul_comm R⁻¹, and_self]

theorem raw_join_eye (x y : K) : raw.join (eye n x) (eye n y) = eye n (x + y) :=
  add_eye x y

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {R x y c H : K}

theorem raw_meet_eye (hx : 0 < x) (hy : 0 < y) :
    raw.meet (eye n x) (eye n y) = eye n (x * y / (x + y)) := by
  simp only [raw, inv_eye, add_eye]
  have := pos_inv hx
  have := pos_inv hy
  congr 1; grind

theorem lc_meet : lc raw.meet = eye n (1 / 3 : K) := by
  have h : (0 : K) < 1 := by grind
  unfold lc
  simp only [raw_meet_eye h h, add_eye, inv_eye, sub_eye]
  congr 1; grind

theorem lc_join : lc raw.join = eye n (2 / 3 : K) := by
  simp only [lc, raw_join_eye, add_eye, inv_eye, sub_eye]
  congr 1; grind

private theorem normalize (hr : 0 < R) (hc : 0 < c) (hh : 0 < H) :
    ((H + R⁻¹ * 1)⁻¹ + R⁻¹ * c)⁻¹ = corr R c H := by
  have hp := pos_inv hr
  have hv : 0 < H + 1 / R := by rw [Field.div_eq_mul_inv, Semiring.one_mul]; grind
  have := pos_inv hv
  have := pos_mul hp hc
  have := pos_div (pos_mul hc hv) hr
  unfold corr
  grind

theorem correct_eye (hr : 0 < R) (hc : 0 < c) (hh : 0 < H)
    {f : Diag n K → Diag n K → Diag n K} {A B : Diag n K}
    (hraw : f A B = eye n H) (hlc : lc f = eye n c) :
    correct R f A B = eye n (corr R c H) := by
  rw [correct, hraw, hlc, scale_eye, scale_eye, add_eye, inv_eye, add_eye, inv_eye,
    normalize hr hc hh]

theorem meet_eye (hr : 0 < R) (hx : 0 < x) (hy : 0 < y) :
    (ops n R).meet (eye n x) (eye n y) = eye n ((corrected R).meet x y) :=
  correct_eye hr (pos_div (by grind) (by grind)) (pos_div (pos_mul hx hy) (by grind))
    (raw_meet_eye hx hy) lc_meet

theorem join_eye (hr : 0 < R) (hx : 0 < x) (hy : 0 < y) :
    (ops n R).join (eye n x) (eye n y) = eye n ((corrected R).join x y) :=
  correct_eye hr (pos_div (by grind) (by grind)) (by grind) (raw_join_eye x y) lc_join

theorem boolean_eq (hr : 0 < R) (hx : 0 < x) (hy : 0 < y) :
    (boolean R).meet x y = (corrected R).meet x y ∧
    (boolean R).join x y = (corrected R).join x y := by
  obtain ⟨hm, hj⟩ := boolean_dim_one R x y
  rw [meet_eye hr hx hy, eye_entry] at hm
  rw [join_eye hr hx hy, eye_entry] at hj
  exact ⟨hm.symm, hj.symm⟩

#print axioms lc_meet
#print axioms lc_join
#print axioms meet_eye
#print axioms join_eye
#print axioms boolean_dim_one
#print axioms boolean_eq

end CCV.Pressure.Matrix
