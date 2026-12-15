import CCV.SeedCursor.Patch
import CCV.BuildCursor.Series
import CCV.MixedCursor.Interface
import CCV.MixedBoot.Address

namespace CCV.SeedCursor
open BuildCursor RowCursor IndexExpr

variable {z i h : Nat} (A : MixedCursor.Arithmetic)

def unitWire (p a b : E) : Wire :=
  .iteLt (.var 0) p.wk a.wk (.iteLt p.wk (.var 0) a.wk b.wk)

theorem unitWire_ok (p a b : E) (z i : Nat) :
    BusOK z i (unitWire p a b) (fun j => if j = val z i p then val z i b else val z i a) := by
  intro j
  change (if j < wireVal z i p.wk j then wireVal z i a.wk j else
    if wireVal z i p.wk j < j then wireVal z i a.wk j else wireVal z i b.wk j) = _
  simp only [wk]
  split <;> split <;> first | rfl | omega | split <;> first | rfl | omega

def back (s w p : E) (x y : Wire) : Plan Wire :=
  chain (literal false) fun a =>
  chain (literal true) fun b =>
  A.grid w (signPad s a x) (concat s y a.wk) (unitWire p a b)

theorem back_models (s w p : E) {x y : Wire} {X Y : Sharing.Bus}
    (hx : BusOK z i x X) (hy : BusOK z i y Y) :
    Models z i (BusOK z i) (back A s w p x y)
      (MixedBoot.backB (val z i s) (val z i w) (val z i p) X Y) := by
  unfold back MixedBoot.backB
  refine (literal_models z i false).chain fun a u ha => ?_
  refine (literal_models z i true).chain fun b t hb => ?_
  rw [← show val z i a = u from ha, ← show val z i b = t from hb]
  exact A.grid_models w (signPad_ok s a hx) (hy.concat (fun _ => wk ..) s) (unitWire_ok p a b z i)

def lane (s w p cells cut : E) (x y : E → Term 1) : Plan Wire :=
  chain (patchWord s cells cut x) fun u =>
  chain (patchWord s cells cut y) (back A s w p u)

theorem lane_models (s w p cells cut : E) (x y : E → Term 1) (X Y : Words.Word)
    (hc : val z i cells = Sharing.slots h)
    (hx : ∀ t, Encoding.Circuit.clip (val z i cut) ((x t).eval z (arg i)) = X (val z i t))
    (hy : ∀ t, Encoding.Circuit.clip (val z i cut) ((y t).eval z (arg i)) = Y (val z i t)) :
    Models z i (BusOK z i) (lane A s w p cells cut x y)
      (MixedBoot.laneB (val z i s) (val z i w) (val z i p) h id X Y) := by
  unfold lane MixedBoot.laneB
  exact (patchWord_models s cells cut x X hc hx).chain fun _ _ hu =>
    (patchWord_models s cells cut y Y hc hy).chain fun _ _ hv => back_models A s w p hu hv

#print axioms back_models
#print axioms lane_models

end CCV.SeedCursor
