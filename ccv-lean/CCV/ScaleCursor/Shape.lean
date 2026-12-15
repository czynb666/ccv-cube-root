import CCV.MixedCursor.Interface
import CCV.BuildCursor.Series
import CCV.MixedRoots.Step

namespace CCV.ScaleCursor
open BuildCursor IndexExpr MixedRoots

def weightE (m j : E) : E := j + 1 + m * (j / m)

theorem val_weightE (z i : Nat) (m j : E) :
    val z i (weightE m j) = MixedSeries.weight (val z i m) (val z i j) := rfl

def widthE (n b : E) : E := (Step.clearWidth (.ofExpr n) (.ofExpr b)).term

theorem val_widthE (z i : Nat) (n b : E) :
    val z i (widthE n b) = MixedClear.width (val z i n) (val z i b) :=
  (Step.clearWidth (.ofExpr n) (.ofExpr b)).spec z (arg i)

/-- `n` determines the height; the number of active leaves can be smaller. -/
def prodNE (W n : E) : E := (Step.prod (.ofExpr W) (.ceil (.ofExpr n))).term

theorem val_prodNE (z i : Nat) (W n : E) :
    val z i (prodNE W n) = MixedClear.prodN (val z i W) (Series.rounds (val z i n)) :=
  (Step.prod (.ofExpr W) (.ceil (.ofExpr n))).spec z (arg i)

def laneNE (n b : E) : E := (Step.lane (.ofExpr n) (.ofExpr b)).term

theorem val_laneNE (z i : Nat) (n b : E) :
    val z i (laneNE n b) = MixedClear.laneN (val z i n) (val z i b) :=
  (Step.lane (.ofExpr n) (.ofExpr b)).spec z (arg i)

def tempE (m L b p w : E) : E :=
  (Step.temp (.ofExpr m) (.ofExpr L) (.ofExpr b) (.ofExpr p) (.ofExpr w)).term

theorem val_tempE (z i : Nat) (m L b p w : E) : val z i (tempE m L b p w) =
    MixedTail.temp (val z i m) (val z i L) (val z i b) (val z i p) (val z i w) :=
  (Step.temp (.ofExpr m) (.ofExpr L) (.ofExpr b) (.ofExpr p) (.ofExpr w)).spec z (arg i)

def scaleNE (m L b p w : E) : E :=
  (Step.scale (.ofExpr m) (.ofExpr L) (.ofExpr b) (.ofExpr p) (.ofExpr w)).term

theorem val_scaleNE (z i : Nat) (m L b p w : E) : val z i (scaleNE m L b p w) =
    MixedTail.scaleN (val z i m) (val z i L) (val z i b) (val z i p) (val z i w) :=
  (Step.scale (.ofExpr m) (.ofExpr L) (.ofExpr b) (.ofExpr p) (.ofExpr w)).spec z (arg i)

def cellNE (m L b p w : E) : E :=
  (Step.cell (.ofExpr m) (.ofExpr L) (.ofExpr b) (.ofExpr p) (.ofExpr w)).term

theorem val_cellNE (z i : Nat) (m L b p w : E) : val z i (cellNE m L b p w) =
    MixedTail.cellN (val z i m) (val z i L) (val z i b) (val z i p) (val z i w) :=
  (Step.cell (.ofExpr m) (.ofExpr L) (.ofExpr b) (.ofExpr p) (.ofExpr w)).spec z (arg i)

/-- Branch on the table index, leaving the independent bit binder untouched. -/
def selectBus (j n : E) (x y : Wire) : Wire := .iteLt j.wk n.wk x y

theorem selectBus_ok {z i : Nat} (j n : E) {x X y Y} (hx : BusOK z i x X) (hy : BusOK z i y Y) :
    BusOK z i (selectBus j n x y) (if val z i j < val z i n then X else Y) := by
  intro t
  change (if wireVal z i j.wk t < wireVal z i n.wk t then wireVal z i x t else wireVal z i y t) = _
  rw [wk, wk, hx t, hy t]
  split <;> rfl

#print axioms val_laneNE
#print axioms val_cellNE
#print axioms selectBus_ok

end CCV.ScaleCursor
