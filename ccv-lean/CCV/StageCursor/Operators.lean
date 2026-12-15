import CCV.StageCursor.Interface

namespace CCV.StageCursor
open BuildCursor
open Sharing (Bus Build)

abbrev Binary (α : Type) := E → E → Wire → Wire → Plan α

/-- Use the power of two as the first argument, never a dynamic exponent. -/
def BinSpec {α A : Type} (R : Nat → Nat → α → A → Prop) (a : Binary α)
    (p : Nat → Nat → Bus → Bus → Build A) : Prop :=
  ∀ {z i H : Nat} {h : E} (w : E) {x X y Y}, val z i h = 2^H → BusOK z i x X → BusOK z i y Y →
    Models z i (R z i) (a h w x y) (p H (val z i w) X Y)

abbrev Shift := E → E → Wire → Plan Wire
def ShiftSpec (a : Shift) (p : Nat → Nat → Bus → Build Bus) : Prop :=
  ∀ {z i : Nat} (w k : E) {x X}, BusOK z i x X →
    Models z i (BusOK z i) (a w k x) (p (val z i w) (val z i k) X)

structure Alu where
  unit : E → E → Plan Wire
  zero : E → Plan Wire
  choose : E → E → Wire → Wire → Plan Wire
  low : Shift
  drop : Shift
  push : Shift
  add : Binary Wire
  sub : Binary Wire
  ule : Binary E
  ult : Binary E
  times : Binary Wire
  zsum : E → E → Cols → Plan Wire
  zdot : E → E → Cols → Cols → Plan Wire
  unit_models : ∀ {z i : Nat} (w k : E), Models z i (BusOK z i) (unit w k) (Sharing.unitB (val z i w) (val z i k))
  zero_models : ∀ {z i : Nat} (w : E), Models z i (BusOK z i) (zero w) (Sharing.zeroB (val z i w))
  choose_models : ∀ {z i : Nat} (w c : E) {x X y Y}, BusOK z i x X → BusOK z i y Y →
    Models z i (BusOK z i) (choose w c x y) (Sharing.chooseB (val z i w) (val z i c) X Y)
  low_models : ShiftSpec low Sharing.lowB
  drop_models : ShiftSpec drop Sharing.dropB
  push_models : ShiftSpec push Sharing.pushB
  add_models : BinSpec BusOK add Sharing.addB
  sub_models : BinSpec BusOK sub Sharing.subB
  ule_models : BinSpec PinOK ule Sharing.uleB
  ult_models : BinSpec PinOK ult Sharing.ultB
  times_models : BinSpec BusOK times Sharing.timesB
  zsum_models : ∀ {z i : Nat} (W n : E) {x X}, ColsOK z i x X →
    Models z i (BusOK z i) (zsum W n x) (SeriesDag.zsumB (val z i W) (val z i n) X)
  zdot_models : ∀ {z i : Nat} (W n : E) {x X y Y}, ColsOK z i x X → ColsOK z i y Y →
    Models z i (BusOK z i) (zdot W n x y) (SeriesDag.zdotB (val z i W) (val z i n) X Y)

end CCV.StageCursor
