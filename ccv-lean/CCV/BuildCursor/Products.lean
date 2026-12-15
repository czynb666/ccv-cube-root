import CCV.BuildCursor.Arith
import CCV.BuildCursor.Wiring
import CCV.Sharing.TreeWideDefs

namespace CCV.BuildCursor
open Sharing IndexExpr

abbrev Rows := E → Wire
abbrev RowsOK (z i : Nat) := Table z i (BusOK z i)

variable {z i H h t : Nat} {P Q T : E} {x y : Wire} {X Y : Bus} {f g : Rows} {F G : Nat → Bus}

theorem PinOK.broadcast {a : E} {A : Nat} (ha : PinOK z i a A) : BusOK z i a.wk (fun _ => A) :=
  fun j => (wk z i j a).trans ha

def sumTree (P T w n : E) (f : Rows) : Plan Wire :=
  chain (literal false) fun a => (adder P w).tree T n a.wk f

theorem sumTree_models (w n : E) (hp : val z i P = 2^H) (ht : val z i T = 2^t)
    (hf : RowsOK z i f F) :
    Models z i (BusOK z i) (sumTree P T w n f) (sumTreeB H t (val z i w) (val z i n) F) := by
  unfold sumTree sumTreeB
  exact (literal_models z i false).chain fun _ _ ha =>
    (adder_law w hp).tree ht n ha.broadcast hf

def partials (w : E) (x y : Wire) : Plan Rows :=
  tabulate w (1+w) (fun k => partialRow w k x y)

theorem partials_models (w : E) (hx : BusOK z i x X) (hy : BusOK z i y Y) :
    Models z i (RowsOK z i) (partials w x y)
      (parB (val z i w) (shiftedPartialN (val z i w)) (fun k => shiftedPartialB (val z i w) k X Y)) :=
  tabulate_models (n := 1+w) (k := w) (fun t => partialRow_models w t hx hy) (fun _ _ _ => rfl)

def mulWord (P Q w : E) (x y : Wire) : Plan Wire :=
  chain (partials w x y) (sumTree P Q (2*w) w)

def times (P w : E) := mulWord P P w

theorem mulWord_models (w : E) (hp : val z i P = 2^H) (hq : val z i Q = 2^h)
    (hx : BusOK z i x X) (hy : BusOK z i y Y) :
    Models z i (BusOK z i) (mulWord P Q w x y) (mulWordB H h (val z i w) X Y) := by
  unfold mulWord mulWordB
  exact (partials_models w hx hy).chain fun _ _ hf => sumTree_models (2*w) w hp hq hf

theorem times_models (w : E) (hp : val z i P = 2^H) (hx : BusOK z i x X) (hy : BusOK z i y Y) :
    Models z i (BusOK z i) (times P w x y) (timesB H (val z i w) X Y) :=
  mulWord_models w hp hp hx hy

def sumSize (P T w : E) := 1 + (T-1)*(adder P w).width
def mulSize (P Q w : E) := w*(1+w) + sumSize P Q (2*w)

theorem sumSize_eq (w : E) (hp : val z i P = 2^H) (ht : val z i T = 2^t) :
    val z i (sumSize P T w) = sumTreeN H t (val z i w) := by
  change 1 + (val z i T-1)*val z i (adder P w).width = _
  rw [ht, add_size w hp]; rfl

theorem mulSize_eq (w : E) (hp : val z i P = 2^H) (hq : val z i Q = 2^h) :
    val z i (mulSize P Q w) = mulWordN H h (val z i w) :=
  congrArg (val z i w * shiftedPartialN (val z i w) + ·) (sumSize_eq (2*w) hp hq)

def sumWide (P T t w n : E) (f : Rows) : Plan Wire :=
  chain (literal false) fun a => (adder P (w+t)).tree T n a.wk
    (fun k => switchBit w (f k) a.wk)
where
  switchBit (w : E) (x y : Wire) : Wire := .iteLt (.var 0) w.wk x y

theorem sumWide_models (t' w n : E) (hp : val z i P = 2^H) (ht : val z i T = 2^t)
    (het : val z i t' = t) (hf : RowsOK z i f F) :
    Models z i (BusOK z i) (sumWide P T t' w n f) (sumWideB H t (val z i w) (val z i n) F) := by
  unfold sumWide sumWideB
  refine (literal_models z i false).chain ?_
  intro a A ha
  rw [← het]
  refine (adder_law (w+t') hp).tree (ht.trans (congrArg (2^·) het.symm)) n ha.broadcast ?_
  intro k j
  change (if j < wireVal z i w.wk j then wireVal z i (f k) j else wireVal z i a.wk j) = _
  rw [wk, hf k j, ha.broadcast j]; rfl

def dotWord (P Q T t w n : E) (f g : Rows) : Plan Wire :=
  chain (tabulate n (mulSize P Q w) fun k => mulWord P Q w (f k) (g k))
    (sumWide P T t (2*w) n)

theorem dotWord_models (t' w n : E) (hp : val z i P = 2^H) (hq : val z i Q = 2^h)
    (ht : val z i T = 2^t) (het : val z i t' = t) (hf : RowsOK z i f F) (hg : RowsOK z i g G) :
    Models z i (BusOK z i) (dotWord P Q T t' w n f g) (dotWordB H h t (val z i w) (val z i n) F G) := by
  unfold dotWord dotWordB
  rw [← mulSize_eq w hp hq]
  refine Models.chain (R := RowsOK z i) ?_ (fun _ _ hs => sumWide_models t' (2*w) n hp ht het hs)
  exact tabulate_models (fun k => mulWord_models w hp hq (hf k) (hg k))
    (fun _ _ _ => (mulWordB_size ..).trans (mulSize_eq w hp hq).symm)

#print axioms sumTree_models
#print axioms partials_models
#print axioms mulWord_models
#print axioms times_models
#print axioms sumWide_models
#print axioms dotWord_models

end CCV.BuildCursor
