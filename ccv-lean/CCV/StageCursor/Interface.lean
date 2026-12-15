import CCV.BuildCursor.Compose
import CCV.IndexExpr.Value
import CCV.Mantissa.UpdateCost

namespace CCV.StageCursor
open BuildCursor SeriesDag

abbrev Cols := E → Wire
abbrev Grid := E → Cols
abbrev State := E → Wire × Wire
abbrev ColsOK (z i : Nat) := Table z i (BusOK z i)
abbrev GridOK (z i : Nat) := Table z i (ColsOK z i)
abbrev StateOK (z i : Nat) := Table z i (Both (BusOK z i) (BusOK z i))

structure Masks where
  plus : E → E
  minus : E → E
  inv : E → E → E
  lhs : E → E → E
  rhs : E → E → E

structure MasksOK (z i : Nat) (p : Masks) (P : Pins) : Prop where
  plus : Table z i (PinOK z i) p.plus P.plus
  minus : Table z i (PinOK z i) p.minus P.minus
  inv : Table z i (Table z i (PinOK z i)) p.inv P.inv
  lhs : Table z i (Table z i (PinOK z i)) p.lhs P.lhs
  rhs : Table z i (Table z i (PinOK z i)) p.rhs P.rhs

/-- Each component is one finite syntactic plan. Correctness relates its
    whole emitted segment, including unused gates, to the original builder. -/
structure Engine where
  eval : E → E → Masks → Cols → Plan Cols
  models : ∀ {z i : Nat} (B m : E) {p P q Q}, MasksOK z i p P → ColsOK z i q Q →
    Models z i (ColsOK z i) (eval B m p q) (evalB (val z i B) (val z i m) P Q)

structure Mant where
  rates : E → E → E → Masks → State → Plan Cols
  advance : E → E → E → State → Cols → Plan State
  test : E → E → E → State → Plan (E → E)
  rates_models : ∀ {z i : Nat} (m B j : E) {p P s S}, MasksOK z i p P → StateOK z i s S →
    Models z i (ColsOK z i) (rates m B j p s) (Dynamic.ratesB (val z i m) (val z i B) (val z i j) P S)
  advance_models : ∀ {z i : Nat} (m B j : E) {s S u U}, StateOK z i s S → ColsOK z i u U →
    Models z i (StateOK z i) (advance m B j s u) (Mantissa.advanceB (val z i m) (val z i B) (val z i j) S U)
  test_models : ∀ {z i : Nat} (m B j : E) {s S}, StateOK z i s S →
    Models z i (Table z i (PinOK z i)) (test m B j s) (Mantissa.testB (val z i m) (val z i B) (val z i j) S)

structure Divider where
  divide : E → Wire → Wire → Plan Wire
  models : ∀ {z i : Nat} (w : E) {x X y Y}, BusOK z i x X → BusOK z i y Y →
    Models z i (BusOK z i) (divide w x y) (Sharing.divideB (val z i w) X Y)

end CCV.StageCursor
