import CCV.BuildCursor.Core
import CCV.BuildCursor.Leaf

namespace CCV.BuildCursor
open Sharing IndexExpr

variable {z i : Nat} {x y : Wire} {X Y : Bus}

def literal (c : Bool) : Plan E := straight 1 id (fun _ _ => .lit c)

theorem literal_models (z i : Nat) (c : Bool) :
    Models z i (PinOK z i) (literal c) (treeLitB c) := by
  refine straight_models (fun _ => rfl) (fun _ => rfl) ?_
  intro b j hj
  change val z i j < 1 at hj
  rw [show val z i j = 0 by omega]; rfl

def linear (b : E) : Wire := b.wk + .var 0

theorem linear_ok (b : E) (z i : Nat) : BusOK z i (linear b) (fun t => val z i b + t) :=
  fun t => congrArg (· + t) (wk z i t b)

theorem singles_ok (b : E) (z i w : Nat) (f : Words.Word) (src : Bus) :
    BusOK z i (linear b) (patches w 0 f src (val z i b)).out :=
  fun t => (linear_ok b z i t).trans (Leaf.flat_out ..).symm

def unit (w j : E) := straight w linear (Leaf.unitGate w j)
def low (w n : E) (x : Wire) := straight w linear (Leaf.lowGate w n (read x))
def drop (w k : E) (x : Wire) := straight w linear (Leaf.dropGate w k (read x))
def pushWord (w k : E) (x : Wire) := straight w linear (Leaf.pushGate w k (read x))
def zero (w : E) := straight w linear (Leaf.zeroGate w)

theorem unit_models (z i : Nat) (w j : E) :
    Models z i (BusOK z i) (unit w j) (unitB (val z i w) (val z i j)) :=
  straight_models (fun _ => (unitN_eq _).symm) (fun b => singles_ok b z i _ _ _)
    (fun _ _ h => Leaf.eval_unitGate h)

theorem low_models (w n : E) (hx : BusOK z i x X) :
    Models z i (BusOK z i) (low w n x) (lowB (val z i w) (val z i n) X) :=
  straight_models (fun _ => (lowN_eq _).symm) (fun b => singles_ok b z i _ _ _)
    (fun _ _ h => Leaf.eval_lowGate hx.read h)

theorem drop_models (w k : E) (hx : BusOK z i x X) :
    Models z i (BusOK z i) (drop w k x) (dropB (val z i w) (val z i k) X) :=
  straight_models (fun _ => (dropN_eq _).symm) (fun b => singles_ok b z i _ _ _)
    (fun _ _ h => Leaf.eval_dropGate hx.read h)

theorem pushWord_models (w k : E) (hx : BusOK z i x X) :
    Models z i (BusOK z i) (pushWord w k x) (pushB (val z i w) (val z i k) X) :=
  straight_models (fun _ => (pushN_eq _).symm) (fun b => singles_ok b z i _ _ _)
    (fun _ _ h => Leaf.eval_pushGate hx.read h)

theorem zero_models (z i : Nat) (w : E) :
    Models z i (BusOK z i) (zero w) (zeroB (val z i w)) :=
  straight_models (fun _ => (zeroN_eq _).symm) (fun b => singles_ok b z i _ _ _)
    (fun _ _ h => Leaf.eval_zeroGate h)

def choose (w c : E) (x y : Wire) : Plan Wire :=
  straight (w * .lit (slots 3)) (fun b => Leaf.laneOut 3 b.wk (.var 0))
    (Leaf.chooseGate w c (read x) (read y))

theorem choose_models (w c : E) (hx : BusOK z i x X) (hy : BusOK z i y Y) :
    Models z i (BusOK z i) (choose w c x y) (chooseB (val z i w) (val z i c) X Y) := by
  refine straight_models (fun _ => rfl) ?_ (fun _ _ h => Leaf.eval_chooseGate hx.read hy.read h)
  intro b t
  change wireVal z i b.wk t + t * slots 3 + (slots 3 - 1) = _
  rw [wk]; rfl

def partialRow (w k : E) (x y : Wire) : Plan Wire :=
  straight (1+w) (fun b => Leaf.shiftedPartialOut w.wk k.wk id id b.wk (.var 0))
    (Leaf.shiftedPartialGate w k (read x) (read y))

theorem partialRow_models (w k : E) (hx : BusOK z i x X) (hy : BusOK z i y Y) :
    Models z i (BusOK z i) (partialRow w k x y) (shiftedPartialB (val z i w) (val z i k) X Y) := by
  refine straight_models (fun _ => rfl) ?_
    (fun _ _ h => Leaf.eval_shiftedPartialGate hx.read hy.read h)
  intro b t
  have h := Leaf.eval_shiftedPartialOut (w := w) (i := k) (b := b) (bit := .lit t) hx.read hy.read
  refine Eq.trans ?_ h
  change (if t < wireVal z i k.wk t + wireVal z i w.wk t then
    if t < wireVal z i k.wk t then wireVal z i b.wk t else
      wireVal z i b.wk t + 1 + (t-wireVal z i k.wk t) else wireVal z i b.wk t) = _
  simp only [wk]
  rfl

#print axioms literal_models
#print axioms unit_models
#print axioms low_models
#print axioms drop_models
#print axioms pushWord_models
#print axioms zero_models
#print axioms choose_models
#print axioms partialRow_models

end CCV.BuildCursor
