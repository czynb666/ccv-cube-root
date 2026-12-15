import CCV.SolveCursor.Base
import CCV.BuildCursor.Series

namespace CCV.SolveCursor
open BuildCursor MixedCursor MixedDag

def passSize (W n : E) : E :=
  n * (n * cellSize W n) + ((W + EngineCursor.roundsE n * dblSize W n) + n * dotSize W n)

theorem val_passSize (z i : Nat) (W n : E) :
    val z i (passSize W n) = passN (val z i W) (val z i n) := by
  change val z i n * (val z i n * val z i (cellSize W n)) +
    ((val z i W + val z i (EngineCursor.roundsE n) * val z i (dblSize W n)) +
      val z i n * val z i (dotSize W n)) = _
  rw [val_cellSize, EngineCursor.val_roundsE, val_dblSize, val_dotSize]; rfl

def work (n H : E) : E := cover n * (2*H + 2*n + 4) + H + n + 2

theorem val_work (z i : Nat) (n H : E) :
    val z i (work n H) = workWidth (val z i n) (val z i H) := by
  change val z i (cover n) * (2*val z i H + 2*val z i n + 4) + val z i H + val z i n + 2 = _
  rw [cover_eq]; rfl

def solveSize (n H : E) : E :=
  let W := work n H
  W + EngineCursor.roundsE (n+1) * passSize W n

theorem val_solveSize (z i : Nat) (n H : E) :
    val z i (solveSize n H) = solveN (val z i n) (val z i H) := by
  change val z i (work n H) + val z i (EngineCursor.roundsE (n+1)) *
    val z i (passSize (work n H) n) = _
  rw [EngineCursor.val_roundsE, val_passSize, val_work]; rfl

/-- Sign extension aliases existing addresses, with address zero for an empty bus. -/
def pad (w : E) (p : Sys Wire) : Sys Wire where
  u j := signPad w 0 (p.u j)
  A j k := signPad w 0 (p.A j k)
  Q j k l := signPad w 0 (p.Q j k l)

theorem pad_ok {z i : Nat} (w : E) {p P} (hp : IntsOK z i p P) :
    IntsOK z i (pad w p) (padSystem (val z i w) P) where
  u j := signPad_ok w 0 (hp.u j)
  A j k := signPad_ok w 0 (hp.A j k)
  Q j k l := signPad_ok w 0 (hp.Q j k l)

#print axioms val_passSize
#print axioms val_work
#print axioms val_solveSize
#print axioms pad_ok

end CCV.SolveCursor
