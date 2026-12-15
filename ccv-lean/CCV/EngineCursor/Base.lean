import CCV.StageCursor.Operators

namespace CCV.EngineCursor
open StageCursor BuildCursor IndexExpr SeriesDag

structure Literals where
  zero : E → Plan Wire
  one : E → Plan Wire
  pos : E → E → Plan Wire
  neg : E → E → Plan Wire
  plus : E → E → E → E → Plan Wire
  minus : E → E → E → E → Plan Wire
  zero_models : ∀ {z i : Nat} (W : E), Models z i (BusOK z i) (zero W) (zlitB (val z i W) 0)
  one_models : ∀ {z i : Nat} (W : E), Models z i (BusOK z i) (one W) (zlitB (val z i W) 1)
  pos_models : ∀ {z i : Nat} (W B : E), Models z i (BusOK z i) (pos W B)
    (zlitB (val z i W) (Series.radix (val z i B)))
  neg_models : ∀ {z i : Nat} (W B : E), Models z i (BusOK z i) (neg W B)
    (zlitB (val z i W) (-Series.radix (val z i B)))
  plus_models : ∀ {z i : Nat} (W B m n : E), Models z i (BusOK z i) (plus W B m n)
    (zlitB (val z i W) (Table.plusVal (val z i B) (val z i m) (val z i n)))
  minus_models : ∀ {z i : Nat} (W B m n : E), Models z i (BusOK z i) (minus W B m n)
    (zlitB (val z i W) (Table.minusVal (val z i B) (val z i m) (val z i n)))

abbrev PairOK (z i : Nat) := Both (GridOK z i) (GridOK z i)

structure MatrixOps where
  init : E → E → Masks → Cols → Plan (Grid × Grid)
  step : E → E → E → Grid × Grid → Plan (Grid × Grid)
  init_models : ∀ {z i : Nat} (B m : E) {p P q Q}, MasksOK z i p P → ColsOK z i q Q →
    Models z i (PairOK z i) (init B m p q) (imatB (val z i B) (val z i m) P Q)
  step_models : ∀ {z i : Nat} (W m k : E) {u U}, PairOK z i u U →
    Models z i (PairOK z i) (step W m k u) (dblStepB (val z i W) (val z i m) (val z i k) U)

structure RowOps where
  step : E → E → E → Masks → Grid → Grid → Plan Grid
  step_models : ∀ {z i : Nat} (B m n : E) {p P s S c C},
    MasksOK z i p P → GridOK z i s S → GridOK z i c C →
    Models z i (GridOK z i) (step B m n p s c)
      (Table.stepB (val z i B) (val z i m) (val z i n) P S C)

structure SubstOps where
  subst : E → E → Grid → Plan Cols
  models : ∀ {z i : Nat} (B m : E) {c C}, GridOK z i c C →
    Models z i (ColsOK z i) (subst B m c) (substB (val z i B) (val z i m) C)

def w (B m : E) : E := (Sizes.width (.ofExpr B) (.ofExpr m)).term

theorem val_w (z i : Nat) (B m : E) : val z i (w B m) = Series.width (val z i B) (val z i m) :=
  (Sizes.width (.ofExpr B) (.ofExpr m)).spec z (arg i)

def pickLt (u v : E) (x y : Wire) : Wire := .iteLt u.wk v.wk x y

def pickEq (u v : E) (x y : Wire) : Wire := pickLt u v y (pickLt v u y x)

def shr (W k : E) (x : Wire) : Wire :=
  rewire x (Form.least (.ofExpr (.var 0 + k.wk)) (.ofExpr (W.wk - 1))).term

variable {z i : Nat} {x y : Wire} {X Y : Sharing.Bus}

theorem pickLt_ok (u v : E) (hx : BusOK z i x X) (hy : BusOK z i y Y) :
    BusOK z i (pickLt u v x y) (if val z i u < val z i v then X else Y) := by
  intro t
  change (if wireVal z i u.wk t < wireVal z i v.wk t then wireVal z i x t else wireVal z i y t) = _
  rw [wk, wk, hx t, hy t]
  split <;> rfl

theorem pickEq_ok (u v : E) (hx : BusOK z i x X) (hy : BusOK z i y Y) :
    BusOK z i (pickEq u v x y) (if val z i u = val z i v then X else Y) := by
  have h := pickLt_ok u v hy (pickLt_ok v u hy hx)
  have e : (if val z i u < val z i v then Y else if val z i v < val z i u then Y else X) =
      (if val z i u = val z i v then X else Y) := by
    split
    · rw [ite_eq_right (by omega)]
    · split
      · rw [ite_eq_right (by omega)]
      · rw [ite_eq_left (by omega)]
  rw [← e]
  exact h

theorem shr_ok (W k : E) (hx : BusOK z i x X) :
    BusOK z i (shr W k x) (zshr (val z i W) (val z i k) X) := by
  apply hx.rewire (Y := fun t => min (t + val z i k) (val z i W - 1))
  intro t
  refine Eq.trans ((Form.least (.ofExpr (.var 0 + k.wk)) (.ofExpr (W.wk - 1))).spec z
    (push t (arg i))) ?_
  change min (t + wireVal z i k.wk t) (wireVal z i W.wk t - 1) = _
  rw [wk, wk]

#print axioms pickEq_ok
#print axioms shr_ok

end CCV.EngineCursor
