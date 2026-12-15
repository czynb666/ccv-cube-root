import CCV.DivCursor.Branch
import CCV.DivCursor.Pick
import CCV.DivCursor.PickGate

namespace CCV.DivCursor
open BuildCursor StageCursor

variable (a : Alu) {z i : Nat} {x y : Wire} {X Y : Sharing.Bus}

/-- Padded leaves alias the single zero pin from the leading-bit tests. -/
private def leaves (w : E) (rows : Cols) (zero : E) : Cols :=
  fun j => switch j w (rows j) zero.wk

private theorem leaves_ok (w : E) {rows Rows zero Zero}
    (hr : ColsOK z i rows Rows) (hz : PinOK z i zero Zero) :
    ColsOK z i (leaves w rows zero)
      (fun j => if j < val z i w then Rows j else fun _ => Zero) := by
  intro j
  exact switch_ok j w (hr j) (fun bit => (wk z i bit zero).trans hz)

def quotient (w : E) (x y : Wire) : Plan Wire :=
  chain (lead a (heightSpan w) (workBits w) w y) fun l =>
  chain (branches a w x y l.1 l.2.1) fun rows =>
  pick a (workBits w) (roundSpan w) 0 l.2.1 (leaves w rows l.2.2)

theorem quotient_models (w : E) (hx : BusOK z i x X) (hy : BusOK z i y Y) :
    Models z i (BusOK z i) (quotient a w x y) (Sharing.quotientB (val z i w) X Y) := by
  unfold quotient Sharing.quotientB
  refine (lead_models a (workBits w) w (val_heightSpan w) hy).chain fun _ _ hl => ?_
  refine (branches_models a w hx hy hl.1 hl.2.1).chain fun _ _ hr => ?_
  exact pick_models pick_law a (workBits w) 0 (val_roundSpan w) hl.2.1 (leaves_ok w hr hl.2.2)

def divRun (w : E) (x y : Wire) : Plan (Wire × Wire × Wire) :=
  chain (a.low (workBits w) w x) fun u =>
  chain (a.low (workBits w) w y) fun v =>
  chain (quotient a w u v) fun q => skip (u, v, q)

theorem divRun_models (w : E) (hx : BusOK z i x X) (hy : BusOK z i y Y) :
    Models z i (Both (BusOK z i) (Both (BusOK z i) (BusOK z i))) (divRun a w x y)
      (Sharing.divRunB (val z i w) X Y) := by
  unfold divRun Sharing.divRunB
  refine (a.low_models (workBits w) w hx).chain fun _ _ hu => ?_
  refine (a.low_models (workBits w) w hy).chain fun _ _ hv => ?_
  exact (quotient_models a w hu hv).chain fun _ _ hq => skip_models ⟨hu, hv, hq⟩

def divide (w : E) (x y : Wire) : Plan Wire :=
  chain (divRun a w x y) fun r => skip r.2.2

theorem divide_models (w : E) (hx : BusOK z i x X) (hy : BusOK z i y Y) :
    Models z i (BusOK z i) (divide a w x y) (Sharing.divideB (val z i w) X Y) := by
  unfold divide Sharing.divideB
  exact (divRun_models a w hx hy).chain fun _ _ hr => skip_models hr.2.2

def divider : Divider where
  divide := divide a
  models w := divide_models a w

def nearest (w : E) (x y : Wire) : Plan Wire :=
  chain (divRun a w x y) fun r => adjust a (heightSpan w) (workBits w) r.1 r.2.1 r.2.2

theorem nearest_models (w : E) (hx : BusOK z i x X) (hy : BusOK z i y Y) :
    Models z i (BusOK z i) (nearest a w x y) (Sharing.nearestB (val z i w) X Y) := by
  unfold nearest Sharing.nearestB
  exact (divRun_models a w hx hy).chain fun _ _ hr =>
    adjust_models a (workBits w) (val_heightSpan w) hr.1 hr.2.1 hr.2.2

theorem divide_out (w b : E) (hx : BusOK z i x X) (hy : BusOK z i y Y) (j : Nat) :
    wireVal z i ((divider a).divide w x y b).out j =
      Sharing.divMuxRoot (val z i b) (Sharing.divideN (val z i w)) (val z i w) j :=
  (((divider a).models w hx hy b).out j).trans (Sharing.divideB_root ..)

theorem nearest_out (w b : E) (hx : BusOK z i x X) (hy : BusOK z i y Y) (j : Nat) :
    wireVal z i (nearest a w x y b).out j =
      Sharing.divMuxRoot (val z i b) (Sharing.nearestN (val z i w)) (val z i w) j :=
  ((nearest_models a w hx hy b).out j).trans (Sharing.nearestB_root ..)

#check (divider : CCV.StageCursor.Alu → CCV.StageCursor.Divider)
#print axioms quotient_models
#print axioms divRun_models
#print axioms divide_models
#print axioms divider
#print axioms nearest_models
#print axioms divide_out
#print axioms nearest_out

end CCV.DivCursor
