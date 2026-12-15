import CCV.InverseCursor.MatrixCore

namespace CCV.InverseCursor
open BuildCursor MixedCursor IndexExpr MixedRoots
open MixedClear (Port)
open MixedCoefficients.Ports (Matrix mulB plusB mulN plusN mul_size plus_size)
open Sharing (Build seqB)

set_option autoImplicit false

namespace MatrixPlan

variable {z i : Nat} (f : Fractions) (d : Dots)

private def prodAdd (B : E) (a t : Fraction) (r : Plan Fraction) : Plan Fraction :=
  chain (f.mul B a t) fun u => chain r (f.plus B u)

private theorem prodAdd_models (B : E) {a A t T} {r : Plan Fraction} {R : Build Port}
    (ha : FractionOK z i a A) (ht : FractionOK z i t T) (hr : Models z i (FractionOK z i) r R) :
    Models z i (FractionOK z i) (prodAdd f B a t r)
      (seqB (mulB (val z i B) A T) fun u => seqB R (plusB (val z i B) u)) := by
  unfold prodAdd
  refine (f.mul_models B ha ht).chain fun _ _ hu => ?_
  exact hr.chain fun _ _ hv => f.plus_models B hu hv

private theorem jordanLane_size (B : Nat) (a t x y : Port) (b : Nat) :
    (seqB (mulB B a t) (fun u => seqB (mulB B x y) (plusB B u)) b).size =
      mulN B + (mulN B + plusN B) := by
  simp only [seqB, mul_size, plus_size]

private def jordanStride (B : E) :=
  let m := Coeff.mul (.ofExpr B)
  m + (m + Coeff.plus (.ofExpr B))

def jordan (B n : E) (u : Fraction) (h v : Mat) : Plan Mat :=
  assemble d n (jordanStride B) (prodAdd f B h.a v.a (d.fdot B n u h v)) fun _ j =>
    prodAdd f B h.a (v.z j) (f.mul B v.a (h.z j))

theorem jordan_models (B n : E) {u U h v} {H V : Matrix (val z i n)}
    (hu : FractionOK z i u U) (hh : MatOK z i h H) (hv : MatOK z i v V) :
    Models z i (MatOK z i) (jordan f d B n u h v) (MixedKernel.mjordanB (val z i B) U H V) := by
  unfold jordan MixedKernel.mjordanB
  refine assemble_models d n (jordanStride B) ?_ ?_ ?_
  · exact prodAdd_models f B hh.a hv.a (d.fdot_models B n hu hh hv)
  · intro _ _ _ t j e
    exact prodAdd_models f B hh.a (hv.z t j e) (f.mul_models B hv.a (hh.z t j e))
  · exact fun _ j b => jordanLane_size (val z i B) H.a (V.z j) V.a (H.z j) b

def negative (B n : E) (u : Fraction) (h v : Mat) : Plan Mat :=
  chain (jordan f d B n u h v) fun x =>
  assemble d n (Coeff.neg (.ofExpr B)) (f.neg B u x.a) fun _ j => f.neg B u (x.z j)

theorem negative_models (B n : E) {u U h v} {H V : Matrix (val z i n)}
    (hu : FractionOK z i u U) (hh : MatOK z i h H) (hv : MatOK z i v V) :
    Models z i (MatOK z i) (negative f d B n u h v) (MixedKernel.negativeB (val z i B) U H V) := by
  unfold negative MixedKernel.negativeB
  refine (jordan_models f d B n hu hh hv).chain fun x X hx => ?_
  refine assemble_models d n (Coeff.neg (.ofExpr B)) (f.neg_models B hu hx.a) ?_ ?_
  · exact fun _ _ _ t j e => f.neg_models B hu (hx.z t j e)
  · exact fun _ j b => MixedKernel.neg_size (val z i B) U (X.z j) b

private def solveStride (B : E) :=
  let m := Coeff.mul (.ofExpr B)
  m + (Coeff.minus (.ofExpr B) + m)

/-- The polar quotient is computed once. Each lane reads that same scalar
    and divides its residual by the parent scalar via the swapped buses. -/
def solve (B n : E) (u : Fraction) (p : Mat) (t : Fraction) (x : Mat) : Plan Mat :=
  chain (polar f d B n u p x) fun a =>
  assemble d n (solveStride B) (f.mul B a (recip t)) fun c j =>
    chain (f.mul B c (p.z j)) fun y =>
    chain (minus f B u (x.z j) y) fun r => f.mul B r (recip p.a)

theorem solve_models (B n : E) {u U p t T x} {P X : Matrix (val z i n)}
    (hu : FractionOK z i u U) (hp : MatOK z i p P) (ht : FractionOK z i t T)
    (hx : MatOK z i x X) : Models z i (MatOK z i) (solve f d B n u p t x)
      (MixedKernel.mlinvFromB (val z i B) U P T X) := by
  unfold solve MixedKernel.mlinvFromB
  refine (polar_models f d B n hu hp hx).chain fun _ _ ha => ?_
  refine assemble_models d n (solveStride B) (f.mul_models B ha (recip_ok ht)) ?_ ?_
  · intro _ _ hc r j e
    refine (f.mul_models B hc (hp.z r j e)).chain fun _ _ hy => ?_
    exact (minus_models f B hu (hx.z r j e) hy).chain fun _ _ hr => f.mul_models B hr (recip_ok hp.a)
  · intro _ j b
    simp only [seqB, mul_size, MixedKernel.minus_size]
    rfl

def kernel (B n : E) (u : Fraction) (p : Mat) (t : Fraction) (h v : Mat) : Plan Mat :=
  chain (negative f d B n u h v) (solve f d B n u p t)

theorem kernel_models (B n : E) {u U p t T h v} {P H V : Matrix (val z i n)}
    (hu : FractionOK z i u U) (hp : MatOK z i p P) (ht : FractionOK z i t T)
    (hh : MatOK z i h H) (hv : MatOK z i v V) : Models z i (MatOK z i) (kernel f d B n u p t h v)
      (MixedKernel.mkernelFromB (val z i B) U P T H V) := by
  unfold kernel MixedKernel.mkernelFromB
  exact (negative_models f d B n hu hh hv).chain fun _ _ hx => solve_models f d B n hu hp ht hx

#print axioms jordan_models
#print axioms negative_models
#print axioms solve_models
#print axioms kernel_models

end MatrixPlan

def matrices (f : MixedCursor.Fractions) (d : Dots) : Matrices where
  det := MatrixPlan.det f d
  inv := MatrixPlan.inv f d
  kernel := MatrixPlan.kernel f d
  det_models := MatrixPlan.det_models f d
  inv_models := MatrixPlan.inv_models f d
  kernel_models := MatrixPlan.kernel_models f d

#print axioms matrices

end CCV.InverseCursor
