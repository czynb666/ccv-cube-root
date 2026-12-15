import CCV.Pressure.MatrixCore
import CCV.Pressure.Order

namespace CCV.Pressure.Matrix

open Lean.Grind

/-- Both projection families in the plane signature satisfy these conditions.
    A nonzero entry fixes how to recover the coefficient of `E` in `E A E`. -/
structure Probe (n : Nat) (K : Type) [Field K] where
  E : Mat n K
  idem : mul E E = E
  i : Fin n
  j : Fin n
  nz : E i j ≠ 0

variable {K : Type} [Field K] {n N : Nat}

def Probe.ell (p : Probe n K) (A : Diag n K) :=
  mul p.E (mul A.entry p.E) p.i p.j / p.E p.i p.j

theorem Probe.ell_eye (p : Probe n K) (x : K) : p.ell (eye n x) = x := by
  rw [ell, compress_eye p.E p.idem, Field.div_eq_mul_inv, Semiring.mul_assoc,
    Field.mul_inv_cancel p.nz, Semiring.mul_one]

def Within [LE K] (x y : K) : Prop := x ≤ y + 1 / 8 ∧ y ≤ x + 1 / 8

/-- The coordinatewise closed `1/8` test is at least as permissive as the
    open test. Failure at a single coordinate excludes the candidate. -/
def TopTest [LE K] (P Q : Fin N → Probe n K) (A : Diag n K) : Prop :=
  ∀ i, Within ((P i).ell (readout A)) ((P i).ell (eye n 1)) ∧
       Within ((Q i).ell (readout A)) ((Q i).ell (eye n 1))

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {x : K}

theorem probe_nonempty (hn : 0 < n) : Nonempty (Probe n K) := by
  let i : Fin n := ⟨0, hn⟩
  refine ⟨⟨(eye n 1).entry, ?_, i, i, ?_⟩⟩
  · funext a b; rw [mul_diag_left, eye_entry, Semiring.one_mul]
  · rw [eye_entry]; grind

theorem decode_eq (hx : 0 < x) : decode x = x / (1 + x) := by
  have := pos_inv hx
  unfold decode
  grind

theorem readout_complement (hx : 0 < x) :
    readout (eye n x) = sub (eye n 1) (inv (add (eye n 1) (eye n x))) := by
  rw [readout_eye, add_eye, inv_eye, sub_eye, decode_eq hx]
  congr 1; grind

theorem decode_lt_half (hx : 0 < x) (hu : x < 1) : decode x < 1 / 2 := by
  rw [decode_eq hx, div_lt (by grind)]
  grind

theorem decode_failure (hx : 0 < x) (hu : x < 1) : ¬ Within (decode x) 1 := by
  have := decode_lt_half hx hu
  intro h
  have := h.2
  grind

theorem probe_failure (p : Probe n K) (hx : 0 < x) (hu : x < 1) :
    ¬ Within (p.ell (readout (eye n x))) (p.ell (eye n 1)) := by
  rw [readout_eye, p.ell_eye, p.ell_eye]
  exact decode_failure hx hu

theorem top_failure (hN : 0 < N) (P Q : Fin N → Probe n K) (hx : 0 < x) (hu : x < 1) :
    ¬ TopTest P Q (eye n x) := by
  intro h
  let i : Fin N := ⟨0, hN⟩
  exact probe_failure (P i) hx hu (h i).1

#print axioms compress_eye
#print axioms probe_nonempty
#print axioms Probe.ell_eye
#print axioms readout_complement
#print axioms decode_lt_half
#print axioms decode_failure
#print axioms probe_failure
#print axioms top_failure

end CCV.Pressure.Matrix
