import CCV.MixedCursor.Interface
import CCV.MixedDag.Allocation
import CCV.EngineCursor.Dimensions
import CCV.EngineCursor.Dot
import CCV.BuildCursor.Scan

namespace CCV.SolveCursor
open BuildCursor StageCursor MixedCursor MixedDag SeriesDag IndexExpr

def lev (m t : E) : E := t / m + 1

theorem val_lev (z i : Nat) (m t : E) :
    val z i (lev m t) = MixedSeries.level (val z i m) (val z i t) := rfl

def addSize (W : E) : E := (Sizes.add (.ceil (.ofExpr W)) (.ofExpr W)).term

theorem val_addSize (z i : Nat) (W : E) :
    val z i (addSize W) = Sharing.addN (Series.rounds (val z i W)) (val z i W) :=
  (Sizes.add (.ceil (.ofExpr W)) (.ofExpr W)).spec z (arg i)

def dotSize (W n : E) : E := (Sizes.zdot (.ofExpr W) (.ofExpr n)).term

theorem val_dotSize (z i : Nat) (W n : E) :
    val z i (dotSize W n) = zdotN (val z i W) (val z i n) :=
  (Sizes.zdot (.ofExpr W) (.ofExpr n)).spec z (arg i)

def cellSize (W n : E) : E := n * addSize W + (dotSize W n + addSize W)

theorem val_cellSize (z i : Nat) (W n : E) :
    val z i (cellSize W n) = formCellN (val z i W) (val z i n) := by
  change val z i n * val z i (addSize W) + (val z i (dotSize W n) + val z i (addSize W)) = _
  rw [val_addSize, val_dotSize]; rfl

private def dblCost (W n : Form 1) : Form 1 :=
  let dot := Sizes.zdot W n
  let cell := dot + (dot + (Sizes.wires W + Sizes.add (.ceil W) W))
  Form.named (fun z s => dblN (W.val z s) (n.val z s)) (n * (n * cell))

def dblSize (W n : E) : E := (dblCost (.ofExpr W) (.ofExpr n)).term

theorem val_dblSize (z i : Nat) (W n : E) :
    val z i (dblSize W n) = dblN (val z i W) (val z i n) :=
  (dblCost (.ofExpr W) (.ofExpr n)).spec z (arg i)

structure PassOps where
  run : E → E → E → Sys Wire → Wire → Cols → Plan Cols
  size : E → E → E
  val_size : ∀ (z i : Nat) (W n : E), val z i (size W n) = passN (val z i W) (val z i n)
  models : ∀ {z i : Nat} (W m n : E) {p P x X a A},
    IntsOK z i p P → BusOK z i x X → ColsOK z i a A → Models z i (ColsOK z i)
      (run W m n p x a) (passB (val z i W) (val z i m) (val z i n) P X A)

/-- The final row dots allocate their roots independently of the previous iterate. -/
theorem pass_out (W m n : Nat) (p : MixedSeries.System Sharing.Bus) (x : Sharing.Bus)
    (a a' : MixedDag.Lines) (b : Nat) :
    (passB W m n p x a b).out = (passB W m n p x a' b).out := by
  funext j
  simp only [passB, formB, linB, Sharing.seqB, Sharing.parB, doubleB_size]
  exact EngineCursor.dot_out ..

#print axioms pass_out

end CCV.SolveCursor
