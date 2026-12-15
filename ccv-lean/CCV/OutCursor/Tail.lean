import CCV.OutCursor.Checks
import CCV.OutCursor.Decode
import CCV.MixedCursor.Interface
import CCV.MixedOut.Build

namespace CCV.OutCursor
open BuildCursor StageCursor MixedCursor
open MixedOut (portB tailB checksN rowN)

variable {z i : Nat} {p : Panel} {Q : RowLayout.Grid}
  {f : Grid} {F : MixedSchedule.Route.Outlets}

def port (a : Alu) (P k : E) (p : Panel) (f : Grid) (j : E) : Plan Unit :=
  chain (checks a P k (f j)) fun r =>
    decode (k+1) (p j 0) (p j 1) r.1 r.2.1 r.2.2

private theorem decode_tests (n : E) {N : Nat} (hn : val z i n = N)
    {s t S T} (hs : PinOK z i s S) (ht : PinOK z i t T)
    {r : E × Wire × Wire} {R : MixedSchedule.Readout.Tests N Nat}
    (hr : TestsOK z i r R) :
    Models z i (fun _ _ => True) (decode n s t r.1 r.2.1 r.2.2) (MixedOut.decodeB S T R) := by
  subst N
  unfold PinOK at hs ht
  rw [← hs, ← ht]
  exact decode_models (n := n) (r := R) hr.1 hr.2.1 hr.2.2

theorem port_models (a : Alu) (P k : E) (hp : PanelOK z i p Q) (hf : GridOK z i f F) (j : E) :
    Models z i (fun _ _ => True) (port a P k p f j)
      (portB (val z i P) (val z i k) Q F (val z i j)) := by
  unfold port portB MixedSchedule.Route.addr
  have h0 : PinOK z i (p j 0) (Q (val z i j) 0) := hp j 0
  have h1 : PinOK z i (p j 1) (Q (val z i j) 1) := hp j 1
  have hn : val z i (k+1) = val z i k + 1 := rfl
  exact (checks_models a P k (hf j)).chain fun r R hr =>
    decode_tests (k+1) hn h0 h1 (r := r) (R := R) hr

def tail (a : Alu) (P k : E) (p : Panel) (f : Grid) : Plan Unit :=
  chain (tabulate (2*P) (Layout.port P (k+1)) (port a P k p f)) fun _ => skip ()

theorem tail_models (a : Alu) (P k : E) (hp : PanelOK z i p Q) (hf : GridOK z i f F) :
    Models z i (fun _ _ => True) (tail a P k p f)
      (tailB (val z i P) (val z i k) Q F) := by
  have hs : val z i (Layout.port P (k+1)) =
      checksN (val z i P) (val z i k+1) + rowN (val z i k+1) := Layout.port_eq z i P (k+1)
  rw [tailB, ← hs]
  refine (tabulate_models (k := 2*P) (n := Layout.port P (k+1))
    (p := portB (val z i P) (val z i k) Q F) (port_models a P k hp hf) ?_).chain
    (fun _ _ _ => skip_models trivial)
  exact fun _ _ _ => (MixedOut.port_size ..).trans hs.symm

#print axioms port_models
#print axioms tail_models
end CCV.OutCursor
