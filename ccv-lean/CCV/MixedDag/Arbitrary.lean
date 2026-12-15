import CCV.MixedDag.Linear
import CCV.MixedDag.Width

namespace CCV.MixedDag
open Sharing Series SeriesDag MixedSeries

variable {v : Trace} {ρ : Env} {b d W n r p q : Nat} {A : Matrix} {X : IMat}
  {z : Bus} {a : Lines} {u : IVec}

/-- The doubling block can also be used without a right hand side.
    The same budget handles a subsequent product with a q-bit vector. -/
def linearWidth (n p q : Nat) := n + (idblExp n p (rounds n) + q) + 2

theorem arbitrary_double (hx : SmallMat n p X) (hw : linearWidth n p 0 ≤ W)
    (hA : ZMat v ρ b d W n n A X) (hz : Z v ρ b d W z 0) (hr : r ≤ rounds n) :
    let T := idbl 0 n X r
    Spec v b (doubleB W n A z r) (doubleN W n r) (fun U =>
      ZMat v ρ (b+doubleN W n r) (d+doubleD W n r) W n n U.1 T.1 ∧
      ZMat v ρ (b+doubleN W n r) (d+doubleD W n r) W n n U.2 T.2) := by
  have hu : SmallVec n 0 (fun _ => 0) := fun _ _ => Nat.zero_le _
  exact double_spec (by unfold linearWidth at hw; omega) (idbl_lin_fits hx hu hw) hA hz hr

theorem arbitrary_linear (hx : SmallMat n p X) (hu : SmallVec n q u) (hw : linearWidth n p q ≤ W)
    (hA : ZMat v ρ b d W n n A X) (hz : Z v ρ b d W z 0) (ha : ZVec v ρ b d W n a u) :
    Spec v b (linB W n A z a) (linN W n) (fun y =>
      ZVec v ρ (b+linN W n) (d+linD W n) W n y (solveLinear n X u)) :=
  lin_spec (by unfold linearWidth at hw; omega) (idbl_lin_fits hx hu hw) hA hz ha

#print axioms arbitrary_double
#print axioms arbitrary_linear

end CCV.MixedDag
