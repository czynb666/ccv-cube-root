import CCV.StageCursor.Operators
import CCV.MixedTail.Connect

namespace CCV.MixedCursor
open BuildCursor StageCursor

structure Fraction where
  num : Wire
  den : Wire

structure Sys (α : Type) where
  u : E → α
  A : E → E → α
  Q : E → E → E → α

structure FractionOK (z i : Nat) (a : Fraction) (p : MixedClear.Port) : Prop where
  num : BusOK z i a.num p.num
  den : BusOK z i a.den p.den

structure SysOK {α β : Type} (z i : Nat) (R : α → β → Prop) (a : Sys α) (p : MixedSeries.System β) : Prop where
  u : Table z i R a.u p.u
  A : Table z i (Table z i R) a.A p.A
  Q : Table z i (Table z i (Table z i R)) a.Q p.Q

abbrev PortsOK (z i : Nat) := SysOK z i (FractionOK z i)
abbrev IntsOK (z i : Nat) := SysOK z i (BusOK z i)
abbrev Panel := E → E → E
abbrev PanelOK (z i : Nat) := Table z i (Table z i (PinOK z i))

structure Arithmetic where
  product : E → E → E → E → Cols → Plan Wire
  grid : E → Wire → Wire → Wire → Plan Wire
  product_models : ∀ {z i t : Nat} (W : E) {span : E} (w k : E) {f F},
    val z i span = 2^t → ColsOK z i f F → Models z i (BusOK z i) (product W span w k f)
      (MixedClear.prodB (val z i W) t (val z i w) (val z i k) F)
  grid_models : ∀ {z i : Nat} (w : E) {x X y Y g G}, BusOK z i x X → BusOK z i y Y →
    BusOK z i g G → Models z i (BusOK z i) (grid w x y g) (Sharing.gridTwosB (val z i w) X Y G)

structure Solver where
  compact : E → E → E → Sys Wire → Plan Cols
  models : ∀ {z i : Nat} (m n H : E) {p P}, IntsOK z i p P → Models z i (ColsOK z i)
    (compact m n H p) (MixedDag.compactB (val z i m) (val z i n) (val z i H) P)

structure Clear where
  clear : E → E → E → Sys Fraction → Plan (Wire × Sys Wire)
  models : ∀ {z i : Nat} (m n b : E) {p P}, PortsOK z i p P →
    Models z i (Both (BusOK z i) (IntsOK z i)) (clear m n b p)
      (MixedClear.clearB (val z i m) (val z i n) (val z i b) P)

structure Tail where
  advance : E → E → E → E → E → Wire → Cols → Cols → Plan Cols
  models : ∀ {z i : Nat} (m L b p w : E) {a A x X f F}, BusOK z i a A → ColsOK z i x X →
    ColsOK z i f F → Models z i (ColsOK z i) (advance m L b p w a x f)
      (MixedTail.advanceB (val z i m) (val z i L) (val z i b) (val z i p) (val z i w) A X F)

end CCV.MixedCursor
