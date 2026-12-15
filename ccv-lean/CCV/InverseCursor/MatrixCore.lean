import CCV.InverseCursor.Base

namespace CCV.InverseCursor.MatrixPlan
open BuildCursor MixedCursor IndexExpr MixedRoots
open MixedClear (Port)
open MixedCoefficients.Ports (Matrix swap mulB mul_size)
open Sharing (Build seqB pureB)

set_option autoImplicit false

variable {z i : Nat}

/-- Keep the scalar output available to every lane. Only the symbolic
    stride enters the plan, and the final output pairing adds no gates. -/
def assemble (d : Dots) (n : E) (w : Form 1) (a : Plan Fraction)
    (g : Fraction → E → Plan Fraction) : Plan Mat :=
  chain a fun x =>
  chain (d.lanes n w.term (g x)) fun v => skip ⟨x,v⟩

theorem assemble_models (d : Dots) (n : E) (w : Form 1)
    {a : Plan Fraction} {A : Build Port} {g : Fraction → E → Plan Fraction}
    {G : Port → Fin (val z i n) → Build Port}
    (ha : Models z i (FractionOK z i) a A)
    (each : ∀ x X, FractionOK z i x X → ∀ (t : E) (j : Fin (val z i n)),
      val z i t = j.val → Models z i (FractionOK z i) (g x t) (G X j))
    (stride : ∀ X j b, (G X j b).size = w.val z (arg i)) :
    Models z i (MatOK z i) (assemble d n w a g)
      (seqB A fun X => seqB (MixedKernel.lanesB (val z i n) (w.val z (arg i)) (G X))
        fun V => pureB (⟨X,V⟩ : Matrix (val z i n))) := by
  unfold assemble
  rw [← w.spec z (arg i)]
  refine ha.chain fun x X hx => ?_
  have hv := d.lanes_models n w.term (each x X hx)
    (fun j b => (stride X j b).trans (w.spec z (arg i)).symm)
  exact hv.chain fun _ _ h => skip_models ⟨hx,h⟩

/-- Reciprocal wiring is a bus exchange, not a call to a divider. -/
def recip (a : Fraction) : Fraction := ⟨a.den,a.num⟩

theorem recip_ok {a A} (ha : FractionOK z i a A) :
    FractionOK z i (recip a) (swap A) := ⟨ha.den,ha.num⟩

variable (f : Fractions) (d : Dots)

def minus (B : E) (u a b : Fraction) : Plan Fraction :=
  chain (f.neg B u b) (f.plus B a)

theorem minus_models (B : E) {u U a A b B'} (hu : FractionOK z i u U)
    (ha : FractionOK z i a A) (hb : FractionOK z i b B') :
    Models z i (FractionOK z i) (minus f B u a b) (MixedKernel.minusB (val z i B) U A B') := by
  unfold minus MixedKernel.minusB
  exact (f.neg_models B hu hb).chain fun _ _ h => f.plus_models B ha h

def polar (B n : E) (u : Fraction) (p x : Mat) : Plan Fraction :=
  chain (f.mul B p.a x.a) fun a =>
  chain (d.fdot B n u p x) (minus f B u a)

theorem polar_models (B n : E) {u U p x} {P X : Matrix (val z i n)}
    (hu : FractionOK z i u U) (hp : MatOK z i p P) (hx : MatOK z i x X) :
    Models z i (FractionOK z i) (polar f d B n u p x) (MixedKernel.polarB (val z i B) U P X) := by
  unfold polar MixedKernel.polarB
  refine (f.mul_models B hp.a hx.a).chain fun _ _ ha => ?_
  exact (d.fdot_models B n hu hp hx).chain fun _ _ h => minus_models f B hu ha h

def det (B n : E) (u : Fraction) (p : Mat) := polar f d B n u p p

theorem det_models (B n : E) {u U p} {P : Matrix (val z i n)}
    (hu : FractionOK z i u U) (hp : MatOK z i p P) :
    Models z i (FractionOK z i) (det f d B n u p) (MixedKernel.mdetB (val z i B) U P) :=
  polar_models f d B n hu hp hp

private def invStride (B : E) := Coeff.neg (.ofExpr B) + Coeff.mul (.ofExpr B)

def inv (B n : E) (u : Fraction) (p : Mat) (t : Fraction) : Plan Mat :=
  let q := recip t
  assemble d n (invStride B) (f.mul B q p.a) fun _ j =>
    chain (f.neg B u (p.z j)) (f.mul B q)

theorem inv_models (B n : E) {u U p t T} {P : Matrix (val z i n)}
    (hu : FractionOK z i u U) (hp : MatOK z i p P) (ht : FractionOK z i t T) :
    Models z i (MatOK z i) (inv f d B n u p t) (MixedKernel.minvFromB (val z i B) U P T) := by
  dsimp only [inv, MixedKernel.minvFromB]
  have hq := recip_ok ht
  refine assemble_models d n (invStride B) (f.mul_models B hq hp.a) ?_ ?_
  · intro _ _ _ j k hj
    exact (f.neg_models B hu (hp.z j k hj)).chain fun _ _ hx => f.mul_models B hq hx
  · intro _ j b
    simp only [seqB, MixedKernel.neg_size, mul_size]
    rfl

#print axioms assemble_models
#print axioms polar_models
#print axioms det_models
#print axioms inv_models

end CCV.InverseCursor.MatrixPlan
