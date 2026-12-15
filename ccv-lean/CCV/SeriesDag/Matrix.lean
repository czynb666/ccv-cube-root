import CCV.SeriesDag.MatrixInit
import CCV.SeriesDag.MatrixStep

namespace CCV.SeriesDag
open Sharing Series

variable {v : Trace} {ρ : Env} {b d B m r : Nat} {p : Pins} {q : Mantissa.Lines}
  {g : Nat → Row} {w : IVec}

/-- One copy of each preceding level suffices for all entries of both products. -/
theorem idbl_spec (alu : Alu) (trees : Trees) (ho : NoOverflow B m g w)
    (hp : Knows v ρ b d m p g) (hq : Mantissa.Codes v ρ b d B m q w) (hr : r ≤ rounds m) :
    let W := width B m
    let n := imatN W m + r * dblN W m
    let D := imatD W + r * dblD W m
    let T := idbl B m (imat B g w) r
    Spec v b (idblB B m p q r) n (fun U =>
      ZMat v ρ (b+n) (d+D) W m m U.1 T.1 ∧ ZMat v ρ (b+n) (d+D) W m m U.2 T.2) := by
  induction r with
  | zero =>
    simp only [idblB, idbl, Nat.zero_mul, Nat.add_zero]
    exact imat_spec alu hp hq
  | succ r ih =>
    dsimp only
    rw [idblB, Nat.succ_mul r, Nat.succ_mul r, ← Nat.add_assoc (imatN (width B m) m),
      ← Nat.add_assoc (imatD (width B m)), ← Nat.add_assoc b, ← Nat.add_assoc d]
    refine Spec.seq (ih (Nat.le_of_lt hr)) ?_
    intro U hU
    exact dblStep_spec alu trees ho hr (U := U) hU.1 hU.2

theorem geom_spec (alu : Alu) (trees : Trees) (ho : NoOverflow B m g w)
    (hp : Knows v ρ b d m p g) (hq : Mantissa.Codes v ρ b d B m q w) :
    Spec v b (geomB B m p q) (geomN B m) (fun S =>
      ZMat v ρ (b+geomN B m) (d+geomD B m) (width B m) m m S (igeom B m g w)) :=
  matrixAlias_spec (idbl_spec alu trees ho hp hq (Nat.le_refl _)) (fun _ h => h.2)

#print axioms idbl_spec
#print axioms geom_spec

end CCV.SeriesDag
