import CCV.StageCursor.Operators
import CCV.Sharing.DivSize

namespace CCV.DivCursor
open BuildCursor IndexExpr Words

def workBits (w : E) : E := w * (2*w) + w + 2

private def roundsLevel (w : E) : Level 1 := Level.bits (.ofExpr w)
private def heightLevel (w : E) : Level 1 := (roundsLevel w).twice.plus (.fixed 4)

def roundSpan (w : E) : E := (roundsLevel w).pow
def heightSpan (w : E) : E := (heightLevel w).pow

/-- The row stride counts the active test, the divisor mux and the fixed
    quotient. In particular no addresses from a sample row are required. -/
def branchWidth (w : E) : E :=
  let t := Form.ofExpr (workBits w)
  .lit (Sharing.slots 2) + ((Sizes.choose t).term +
    (Sizes.fixedDiv (heightLevel w) t (roundsLevel w).h).term)

variable {z i : Nat}

theorem val_workBits (w : E) : val z i (workBits w) = divBits (val z i w) := rfl

theorem val_roundSpan (w : E) : val z i (roundSpan w) = 2^Bits.rounds (val z i w) :=
  (roundsLevel w).spec z (arg i)

theorem val_heightSpan (w : E) : val z i (heightSpan w) = 2^Bits.height (val z i w) :=
  (heightLevel w).spec z (arg i)

theorem val_branchWidth (w : E) : val z i (branchWidth w) =
    Sharing.divBranchN (Bits.height (val z i w)) (divBits (val z i w))
      (Bits.rounds (val z i w)) := by
  let t := Form.ofExpr (workBits w)
  let d := Sizes.fixedDiv (heightLevel w) t (roundsLevel w).h
  change Sharing.slots 2 + ((Sizes.choose t).term.eval z (arg i) + d.term.eval z (arg i)) = _
  rw [(Sizes.choose t).spec, d.spec]
  rfl

#print axioms val_heightSpan
#print axioms val_branchWidth

end CCV.DivCursor
