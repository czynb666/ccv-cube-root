import CCV.MixedCursor.Parts
import CCV.MixedRoots.Coeff

namespace CCV.InverseCursor
open BuildCursor MixedCursor
open MixedCoefficients.Ports (Matrix)

set_option autoImplicit false

structure Mat where
  a : Fraction
  z : E → Fraction

/-- Matrix lanes have finite indices, unlike the external tables. -/
def LanesOK {n : Nat} (z i : Nat) (a : E → Fraction) (A : Fin n → MixedClear.Port) : Prop :=
  ∀ (t : E) (j : Fin n), val z i t = j.val → FractionOK z i (a t) (A j)

structure MatOK {n : Nat} (z i : Nat) (x : Mat) (X : Matrix n) : Prop where
  a : FractionOK z i x.a X.a
  z : LanesOK z i x.z X.z

structure Inputs where
  zero : Fraction
  parent : Mat
  basis : E → Mat

structure InputsOK {k : Nat} (z i : Nat) (g : Inputs) (G : MixedKernel.Grid k) : Prop where
  zero : FractionOK z i g.zero G.zero
  parent : MatOK z i g.parent G.parent
  basis : Table z i (MatOK z i) g.basis G.basis

structure Grids where
  grid : E → E → E → E → StageCursor.Cols → Plan Inputs
  grid_models : ∀ {z i : Nat} (B W k p : E) {x X}, StageCursor.ColsOK z i x X →
    Models z i (InputsOK z i) (grid B W k p x)
      (MixedKernel.gridB (val z i B) (val z i W) (val z i k) (val z i p) X)

structure Dots where
  lanes : E → E → (E → Plan Fraction) → Plan (E → Fraction)
  fdot : E → E → Fraction → Mat → Mat → Plan Fraction
  lanes_models : ∀ {z i : Nat} (n N : E) {f : E → Plan Fraction}
    {F : Fin (val z i n) → Sharing.Build MixedClear.Port},
    (∀ (t : E) (j : Fin (val z i n)), val z i t = j.val → Models z i (FractionOK z i) (f t) (F j)) →
    (∀ j b, (F j b).size = val z i N) →
    Models z i (LanesOK z i) (lanes n N f) (MixedKernel.lanesB (val z i n) (val z i N) F)
  fdot_models : ∀ {z i : Nat} (B n : E) {u U x y} {X Y : Matrix (val z i n)},
    FractionOK z i u U → MatOK z i x X → MatOK z i y Y →
    Models z i (FractionOK z i) (fdot B n u x y) (MixedKernel.fdotB (val z i B) U X Y)

structure Matrices where
  det : E → E → Fraction → Mat → Plan Fraction
  inv : E → E → Fraction → Mat → Fraction → Plan Mat
  kernel : E → E → Fraction → Mat → Fraction → Mat → Mat → Plan Mat
  det_models : ∀ {z i : Nat} (B n : E) {u U p} {P : Matrix (val z i n)},
    FractionOK z i u U → MatOK z i p P →
    Models z i (FractionOK z i) (det B n u p) (MixedKernel.mdetB (val z i B) U P)
  inv_models : ∀ {z i : Nat} (B n : E) {u U p d D} {P : Matrix (val z i n)},
    FractionOK z i u U → MatOK z i p P → FractionOK z i d D →
    Models z i (MatOK z i) (inv B n u p d) (MixedKernel.minvFromB (val z i B) U P D)
  kernel_models : ∀ {z i : Nat} (B n : E) {u U p d D h v} {P H V : Matrix (val z i n)},
    FractionOK z i u U → MatOK z i p P → FractionOK z i d D → MatOK z i h H → MatOK z i v V →
    Models z i (MatOK z i) (kernel B n u p d h v) (MixedKernel.mkernelFromB (val z i B) U P D H V)

end CCV.InverseCursor
