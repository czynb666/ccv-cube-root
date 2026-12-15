import CCV.BuildCursor.Series
import CCV.DivCursor.Shape
import CCV.Sharing.Grid

namespace CCV.GridCursor
open BuildCursor

abbrev SignedWire := E × Wire
abbrev SignedOK (z i : Nat) := Both (PinOK z i) (BusOK z i)

abbrev Neg := E → E → Wire → Plan Wire

def NegSpec (neg : Neg) : Prop :=
  ∀ {z i : Nat} (w s : E) {x X}, BusOK z i x X →
    Models z i (BusOK z i) (neg w s x) (Sharing.negateB (val z i w) (val z i s) X)

/-- Unlike `gridB`, `MixedClear.prodB` uses `cover (2*W)` (see `cover_eq`),
    so its inner sum tree has height zero at `W = 0`. -/
abbrev mulB (W : Nat) := Sharing.mulWordB (Series.rounds (2*W)) (Series.rounds (2*W)) W

end CCV.GridCursor
