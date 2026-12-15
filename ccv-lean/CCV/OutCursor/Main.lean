import CCV.MixedCursor.Ends
import CCV.OutCursor.Route
import CCV.OutCursor.Tail

namespace CCV.OutCursor
open BuildCursor StageCursor MixedCursor

def out (a : Alu) (P k : E) (p : Panel) (x : Wire) : Plan Unit :=
  chain (route P (k+1) p x) (tail a P k p)

theorem out_models (a : Alu) {z i : Nat} (P k : E) {p Q x X}
    (hp : PanelOK z i p Q) (hx : BusOK z i x X) :
    Models z i (fun _ _ => True) (out a P k p x)
      (MixedOut.outputB (val z i P) (val z i k) Q X) := by
  unfold out MixedOut.outputB
  exact (route_models P (k+1) hp hx).chain fun _ _ hf => tail_models a P k hp hf

/-- Archive pins are handled by `MixedRoots.Out`. All internal wires used by
    the decoder are still checked against the original physical builders. -/
def output (a : StageCursor.Alu) : MixedCursor.Output where
  out := out a
  models := out_models a

variable {z i : Nat} {p : Panel} {Q : RowLayout.Grid} {x : Wire} {X : Sharing.Bus}

theorem output_size (a : Alu) (P k b : E) (hp : PanelOK z i p Q) (hx : BusOK z i x X) :
    val z i ((output a).out P k p x b).size = MixedOut.totalN (val z i P) (val z i k+1) :=
  ((output a).models P k hp hx b).size.trans (MixedOut.output_size ..)

theorem output_gate (a : Alu) (P k b j : E) (hp : PanelOK z i p Q) (hx : BusOK z i x X)
    {r : Nat} (hi : i < (z+2)^r) (hj : val z i j < MixedOut.totalN (val z i P) (val z i k+1)) :
    (((output a).out P k p x b).emit j r).Spec z i
      ((MixedOut.outputB (val z i P) (val z i k) Q X (val z i b)).gate (val z i j)) := by
  apply ((output a).models P k hp hx b).gate j r hi
  rw [MixedOut.output_size]
  exact hj

/-- The absolute query drives all three lookups: the label and both operands. -/
theorem output_runs (a : Alu) (P k b : E) (hp : PanelOK z i p Q) (hx : BusOK z i x X)
    {r : Nat} (hi : i < (z+2)^r) (hb : val z i b ≤ i)
    (he : i < val z i b + MixedOut.totalN (val z i P) (val z i k+1)) :
    let c := ((output a).out P k p x b).emit (.idNo-b) r
    Sharing.GateRuns c.gen (Replay.parameter z) (c.width z) (c.space z) i
      ((MixedOut.outputB (val z i P) (val z i k) Q X (val z i b)).gate (i-val z i b)) := by
  have hj : val z i (.idNo-b) < MixedOut.totalN (val z i P) (val z i k+1) := by
    change i - val z i b < _
    omega
  have h := output_gate a P k b (.idNo-b) hp hx hi hj
  rw [show val z i (.idNo-b) = i - val z i b from rfl] at h
  exact h.runs

#check (output : CCV.StageCursor.Alu → CCV.MixedCursor.Output)
#print axioms out_models
#print axioms output
#print axioms output_size
#print axioms output_gate
#print axioms output_runs
end CCV.OutCursor
