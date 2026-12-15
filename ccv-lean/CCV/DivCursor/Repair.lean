import CCV.StageCursor.Operators
import CCV.Sharing.DivDefs

namespace CCV.DivCursor
open BuildCursor StageCursor

variable (a : Alu) {z i H : Nat} {h : E}

theorem choose_pin_models (t : E) {c C x X y Y} (hc : PinOK z i c C)
    (hx : BusOK z i x X) (hy : BusOK z i y Y) :
    Models z i (BusOK z i) (a.choose t c x y) (Sharing.chooseB (val z i t) C X Y) := by
  rw [← (show val z i c = C from hc)]
  exact a.choose_models t c hx hy

def inc (h t : E) (q : Wire) : Plan Wire :=
  chain (a.unit t 0) fun u => a.add h t q u

theorem inc_models (t : E) {q Q} (hh : val z i h = 2^H) (hq : BusOK z i q Q) :
    Models z i (BusOK z i) (inc a h t q) (Sharing.incB H (val z i t) Q) := by
  unfold inc Sharing.incB
  exact (a.unit_models t 0).chain fun _ _ hu => a.add_models t hh hq hu

def repair (h t : E) (x y q : Wire) : Plan Wire :=
  chain (inc a h t q) fun r =>
  chain (a.times h t r y) fun prod =>
  chain (a.ule h t prod x) fun c =>
  a.choose t c r q

theorem repair_models (t : E) {x X y Y q Q} (hh : val z i h = 2^H)
    (hx : BusOK z i x X) (hy : BusOK z i y Y) (hq : BusOK z i q Q) :
    Models z i (BusOK z i) (repair a h t x y q) (Sharing.repairB H (val z i t) X Y Q) := by
  unfold repair Sharing.repairB
  refine (inc_models a t hh hq).chain fun _ _ hr => ?_
  refine (a.times_models t hh hr hy).chain fun _ _ hp => ?_
  exact (a.ule_models t hh hp hx).chain fun _ _ hc => choose_pin_models a t hc hr hq

def adjust (h t : E) (x y q : Wire) : Plan Wire :=
  chain (a.times h t q y) fun prod =>
  chain (a.sub h t x prod) fun r =>
  chain (a.add h t r r) fun twice =>
  chain (a.ule h t y twice) fun c =>
  chain (inc a h t q) fun up =>
  a.choose t c up q

theorem adjust_models (t : E) {x X y Y q Q} (hh : val z i h = 2^H)
    (hx : BusOK z i x X) (hy : BusOK z i y Y) (hq : BusOK z i q Q) :
    Models z i (BusOK z i) (adjust a h t x y q) (Sharing.adjustB H (val z i t) X Y Q) := by
  unfold adjust Sharing.adjustB
  refine (a.times_models t hh hq hy).chain fun _ _ hp => ?_
  refine (a.sub_models t hh hx hp).chain fun _ _ hr => ?_
  refine (a.add_models t hh hr hr).chain fun _ _ hd => ?_
  refine (a.ule_models t hh hy hd).chain fun _ _ hc => ?_
  exact (inc_models a t hh hq).chain fun _ _ hu => choose_pin_models a t hc hu hq

#print axioms repair_models
#print axioms adjust_models

end CCV.DivCursor
