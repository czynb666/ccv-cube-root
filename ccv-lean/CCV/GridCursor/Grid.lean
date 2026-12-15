import CCV.GridCursor.Body
import CCV.GridCursor.Unpack

namespace CCV.GridCursor
open BuildCursor StageCursor

variable (a : Alu) {z i : Nat}

def grid (w : E) (x y g : Wire) : Plan Wire :=
  chain (unpack (negate a) w x) fun p =>
  chain (gridBody a w p y g) (pack a (2*w))

theorem grid_models (w : E) {x X y Y g G}
    (hx : BusOK z i x X) (hy : BusOK z i y Y) (hg : BusOK z i g G) :
    Models z i (BusOK z i) (grid a w x y g) (Sharing.gridTwosB (val z i w) X Y G) := by
  unfold grid Sharing.gridTwosB
  refine (unpack_models (negate_models a) w hx).chain fun _ _ hp => ?_
  exact (gridBody_models a w hp hy hg).chain fun _ _ hq => pack_models a (2*w) hq

theorem grid_out (w b : E) {x X y Y g G}
    (hx : BusOK z i x X) (hy : BusOK z i y Y) (hg : BusOK z i g G) (j : Nat) :
    wireVal z i (grid a w x y g b).out j = Sharing.gridRoot (val z i b) (val z i w) j :=
  ((grid_models a w hx hy hg b).out j).trans (Sharing.gridTwosB_root ..)

#print axioms grid_models
#print axioms grid_out

end CCV.GridCursor
