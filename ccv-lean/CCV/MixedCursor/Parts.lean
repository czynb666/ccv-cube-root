import CCV.MixedCursor.Ends
import CCV.MixedInvRoute.Flat
import CCV.MixedDigits.Compile

namespace CCV.MixedCursor
open BuildCursor
open MixedCoefficients.Ports (negB selectB plusB mulB sumB)

set_option autoImplicit false

abbrev PairPlan := E → Fraction → Fraction → Plan Fraction

def Pairs (op : PairPlan) (b : Nat → MixedClear.Port → MixedClear.Port → Sharing.Build MixedClear.Port) :=
  ∀ {z i : Nat} (w : E) {x X y Y}, FractionOK z i x X → FractionOK z i y Y →
    Models z i (FractionOK z i) (op w x y) (b (val z i w) X Y)

structure Fractions where
  neg : PairPlan
  plus : PairPlan
  mul : PairPlan
  select : E → E → Fraction → Fraction → Plan Fraction
  sum : E → E → Fraction → (E → Fraction) → Plan Fraction
  neg_models : Pairs neg negB
  plus_models : Pairs plus plusB
  mul_models : Pairs mul mulB
  select_models : ∀ {z i : Nat} (w f : E) {x X y Y}, FractionOK z i x X → FractionOK z i y Y →
    Models z i (FractionOK z i) (select w f x y) (selectB (val z i w) (val z i f) X Y)
  sum_models : ∀ {z i : Nat} (w n : E) {x X a A}, FractionOK z i x X →
    Table z i (FractionOK z i) a A → Models z i (FractionOK z i) (sum w n x a)
      (sumB (val z i w) (val z i n) X A)

inductive Column where
  | A (r : E)
  | Q (r l : E)

def Column.eval (z i : Nat) : Column → MixedInvRoute.Col
  | .A r => .A (val z i r)
  | .Q r l => .Q (val z i r) (val z i l)

structure Lookup where
  flag : E → E → E → E → Column → Panel → Plan E
  read : E → E → E → E → E → E → E → Panel → (E → E) → Plan E
  flag_models : ∀ {z i : Nat} (m P k j : E) (c : Column) {p Q}, 3 ≤ val z i k+1 →
    PanelOK z i p Q → Models z i (PinOK z i) (flag m P k j c p)
      (MixedInvRoute.flagB (val z i m) (val z i P) (val z i k) (val z i j) (c.eval z i) id Q)
  read_models : ∀ {z i : Nat} (m P k j x y e : E) {p Q a A} {u v : Fin (val z i k+1)} {b : Bool},
    3 ≤ val z i k+1 → val z i x = u.val → val z i y = v.val → val z i e = b.toNat →
    PanelOK z i p Q → Table z i (PinOK z i) a A →
    Models z i (PinOK z i) (read m P k j x y e p a)
      (MixedDigits.Dictionary.readB (val z i m) (val z i P) (val z i j) u v b id Q A)

structure Inverse where
  flat : E → E → E → Panel → Wire → E → Column → Plan Fraction
  models : ∀ {z i : Nat} (m P k t : E) (c : Column) {p Q x X}, 3 ≤ val z i k+1 →
    PanelOK z i p Q → BusOK z i x X → Models z i (FractionOK z i) (flat m P k p x t c)
      (MixedInvRoute.flatB (val z i m) (val z i P) (val z i k) id Q X (val z i t) (c.eval z i))

end CCV.MixedCursor
