import CCV.StageCursor.Operators

namespace CCV.MantCursor
open BuildCursor StageCursor IndexExpr

/-- The strict comparison is threshold first, aligned value second. -/
def readPins (a : Alu) (m w k : E) (u : Cols) : Plan (E → E) :=
  let h := Level.bits (.ofExpr w)
  chain (a.unit w k) fun t =>
  tabulate m (Sizes.borrow h).term fun r => a.ult h.pow w t (u r)

theorem readPins_models (a : Alu) {z i : Nat} (m w k : E) {u U} (hu : ColsOK z i u U) :
    let W := val z i w
    let H := Words.Bits.rounds W
    Models z i (Table z i (PinOK z i)) (readPins a m w k u)
      (Sharing.seqB (Sharing.unitB W (val z i k)) fun t =>
        Sharing.parB (val z i m) (Sharing.ultN H W) fun r => Sharing.ultB H W t (U r)) := by
  intro W H
  let h := Level.bits (.ofExpr w)
  have hh : val z i h.pow = 2^H := h.spec z (arg i)
  have hn : val z i (Sizes.borrow h).term = Sharing.ultN H W := (Sizes.borrow h).spec z (arg i)
  dsimp only [readPins]
  refine (a.unit_models w k).chain ?_
  intro t T ht
  rw [← hn]
  exact tabulate_models (fun r => a.ult_models w hh ht (hu r)) (fun _ _ _ => hn.symm)

#print axioms readPins_models

end CCV.MantCursor
