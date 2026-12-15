import CCV.GridCursor.Core
import CCV.DivCursor.Main

namespace CCV.GridCursor
open BuildCursor DivCursor

variable (a : StageCursor.Alu) {z i : Nat} {p : SignedWire} {P : Sharing.SignedBus}

/-- The unit just beyond the word supplies the zero minuend of `Sharing.negateB`. -/
def negate : Neg := fun w s x =>
  chain (a.unit w w) fun zero =>
  chain (a.sub (roundSpan w) w zero x) fun neg =>
  a.choose w s neg x

theorem negate_models : NegSpec (negate a) := by
  intro z i w s x X hx
  unfold negate Sharing.negateB
  refine (a.unit_models w w).chain fun _ _ hu => ?_
  exact (a.sub_models w (val_roundSpan w) hu hx).chain fun _ _ hn =>
    a.choose_models w s hn hx

def pack (w : E) (p : SignedWire) : Plan Wire :=
  chain (a.low (w+1) w p.2) (negate a (w+1) p.1)

theorem pack_models (w : E) (hp : SignedOK z i p P) :
    Models z i (BusOK z i) (pack a w p) (Sharing.packB (val z i w) P) := by
  unfold pack Sharing.packB
  refine (a.low_models (w+1) w hp.2).chain fun _ _ hu => ?_
  rw [← (show val z i p.1 = P.1 from hp.1)]
  exact negate_models a (w+1) p.1 hu

def gridBody (w : E) (p : SignedWire) (y g : Wire) : Plan SignedWire :=
  chain (a.times (roundSpan (2*w)) w p.2 g) fun prod =>
  chain (a.low (2*w) w y) fun den =>
  chain (DivCursor.nearest a (2*w) prod den) fun q => skip (p.1, q)

theorem gridBody_models (w : E) {y g : Wire} {Y G : Sharing.Bus}
    (hp : SignedOK z i p P) (hy : BusOK z i y Y) (hg : BusOK z i g G) :
    Models z i (SignedOK z i) (gridBody a w p y g) (Sharing.gridB (val z i w) P Y G) := by
  unfold gridBody Sharing.gridB
  refine (a.times_models w (val_roundSpan (2*w)) hp.2 hg).chain fun _ _ hprod => ?_
  refine (a.low_models (2*w) w hy).chain fun _ _ hden => ?_
  exact (DivCursor.nearest_models a (2*w) hprod hden).chain fun _ _ hq =>
    skip_models ⟨hp.1, hq⟩

#print axioms negate_models
#print axioms pack_models
#print axioms gridBody_models

end CCV.GridCursor
