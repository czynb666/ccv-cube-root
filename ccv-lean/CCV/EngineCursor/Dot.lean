import CCV.EngineCursor.Base

namespace CCV.EngineCursor
open StageCursor BuildCursor IndexExpr SeriesDag Sharing

/-- The partial-product rows already have input-independent output addresses.
    This also covers an empty sum and a singleton that aliases its product. -/
theorem dot_out (W n b : Nat) (x y x' y' : Nat → Sharing.Bus) :
    (SeriesDag.zdotB W n x y b).out = (SeriesDag.zdotB W n x' y' b).out := by
  rfl

private def shiftBy (B m k : E) : E := B*3 + B*B*m - (k*3 + k*B*m)

private def substRow (a : StageCursor.Alu) (B m : E) (c : Cols) : Plan Wire :=
  let W := w B m
  chain (tabulate (B+1) W fun k => a.push W (shiftBy B m k) (c k)) (a.zsum W (B+1))

private theorem substRow_models (a : StageCursor.Alu) {z i : Nat} (B m : E) {c C}
    (hc : ColsOK z i c C) :
    Models z i (BusOK z i) (substRow a B m c) (substRowB (val z i B) (val z i m) C) := by
  dsimp only [substRow, substRowB]
  rw [← val_w z i B m, pushN_eq]
  refine Models.chain (R := ColsOK z i) (tabulate_models ?_ ?_) ?_
  · intro k
    exact a.push_models (w B m) (shiftBy B m k) (hc k)
  · intro k _ b
    exact pushN_eq _
  · intro x X hx
    exact a.zsum_models (w B m) (B+1) hx

private def rowCost (B m : E) : Form 1 :=
  let W := Sizes.width (.ofExpr B) (.ofExpr m)
  let n := Form.ofExpr B + 1
  n * Sizes.wires W + Sizes.zsum W n

private theorem val_rowCost (z i : Nat) (B m : E) :
    val z i (rowCost B m).term = substRowN (val z i B) (val z i m) :=
  (rowCost B m).spec z (arg i)

def substitution (a : StageCursor.Alu) : SubstOps where
  subst B m c := tabulate m (rowCost B m).term fun t => substRow a B m (c t)
  models := by
    intro z i B m c C hc
    unfold substB
    rw [← val_rowCost z i B m]
    refine tabulate_models (fun t => substRow_models a B m (hc t)) ?_
    intro t _ b
    simp only [substRowB, seqB, parB, zsumB, sumTreeB_size, val_rowCost, substRowN, zsumN]

#print axioms dot_out
#print axioms substRow_models
#print axioms substitution

end CCV.EngineCursor
