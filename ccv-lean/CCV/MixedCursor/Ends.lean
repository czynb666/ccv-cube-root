import CCV.MixedCursor.Interface
import CCV.MixedGraph.Raw

namespace CCV.MixedCursor
open BuildCursor

structure Input where
  code : E → E → E → Nat → MuxCursor.Code
  spec : ∀ {z i r : Nat} (m P N : E), i < (z+2)^r →
    let C := MixedInput.circuit (val z i m) (val z i P) (val z i N)
    i < C.size → (code m P N r).Spec z i (C.gate i)

structure Boot where
  bank : E → E → E → Plan Wire
  models : ∀ {z i : Nat} (m P k : E) (hn : 3 ≤ val z i k+1),
    Models z i (BusOK z i) (bank m P k) (MixedBoot.bankB hn (val z i m) (val z i P) id)

/-- The archive pin query is compiled separately by MixedRoots. Only the
    physical gate descriptors and segment length are needed here. -/
structure Output where
  out : E → E → Panel → Wire → Plan Unit
  models : ∀ {z i : Nat} (P k : E) {p Q x X}, PanelOK z i p Q → BusOK z i x X →
    Models z i (fun _ _ => True) (out P k p x) (MixedOut.outputB (val z i P) (val z i k) Q X)

structure Coefficients where
  produce : E → E → E → E → Panel → Wire → Plan (Sys Fraction)
  models : ∀ {z i : Nat} (m P k j : E) {p Q x X}, 3 ≤ val z i k+1 →
    val z i j < MixedSchedule.stages (val z i P) → PanelOK z i p Q → BusOK z i x X →
    Models z i (PortsOK z i) (produce m P k j p x)
      (MixedBridge.produce (val z i m) (val z i P) (val z i k) id Q (val z i j) X)

end CCV.MixedCursor
