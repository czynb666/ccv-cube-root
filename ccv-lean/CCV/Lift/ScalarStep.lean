import CCV.Lift.ScalarLoss
import CCV.Model.Machine

namespace CCV.Lift.Scalar

open CCV.Model Positive
variable {F : Type} [Positive F]

/-- The leading product inequalities at arity two, in output port order. -/
structure Ideal (x y a b : F) : Prop where
  left : a ≤ x + y
  right : b ≤ x + y
  product : a * b = x * y

def Charge (a u : F) : Prop := u = a ∨ u = a + half

theorem Charge.bound {a u : F} (h : Charge a u) : a ≤ u ∧ u ≤ a + half := by
  rcases h with rfl | rfl
  · exact ⟨le_refl _, le_add_left _ _⟩
  · exact ⟨le_add_left _ _, le_refl _⟩

theorem Charge.bound_two {a u : F} (h : Charge a u) : a ≤ u ∧ u ≤ a + two :=
  ⟨h.bound.1, le_trans h.bound.2 (add_mono (le_refl _) (le_trans half_le_one one_le_two))⟩

/-- The same ordered pair is used for the ideal bounds and both charges. -/
def Two (x y u v : F) : Prop := ∃ a b, Ideal x y a b ∧ Charge a u ∧ Charge b v

def ideal (b c : Bool) (x y : F) : F × F :=
  match b, c with
  | true, true => (x + y, parallel x y)
  | false, false => (parallel x y, x + y)
  | true, false => (y, x)
  | false, true => (x, y)

theorem ideal_valid (b c : Bool) (x y : F) : Ideal x y (ideal b c x y).1 (ideal b c x y).2 := by
  have h := le_trans (parallel_le_left x y) (le_add_left x y)
  cases b <;> cases c
  · exact ⟨h, le_refl _, (mul_comm _ _).trans (parallel_product x y)⟩
  · exact ⟨le_add_left _ _, le_add_right _ _, rfl⟩
  · exact ⟨le_add_right _ _, le_add_left _ _, mul_comm _ _⟩
  · exact ⟨le_refl _, h, parallel_product _ _⟩

/-- Only a false meet and a true join need the half-unit charge. -/
def corrected (b c : Bool) (x y : F) : F × F :=
  let ab := ideal b c x y
  (if b && c then ab.1 else ab.1 + half, if b || c then ab.2 + half else ab.2)

theorem corrected_two (b c : Bool) (x y : F) :
    Two x y (corrected b c x y).1 (corrected b c x y).2 := by
  refine ⟨_, _, ideal_valid b c x y, ?_, ?_⟩
  · change Charge _ (if b && c then _ else _)
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  · change Charge _ (if b || c then _ else _)
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem corrected_cert {b c : Bool} {R X Y x y : F} (hx : Cert R b X x) (hy : Cert R c Y y) :
    Cert R (b && c) (meet R X Y) (corrected b c x y).1 ∧
    Cert R (b || c) (join R X Y) (corrected b c x y).2 := by
  cases b <;> cases c
  · exact cmp_ff hx hy
  · exact cmp_ft hx hy
  · exact cmp_tf hx hy
  · exact cmp_tt hx hy

inductive Step {F : Type} [Positive F] : BGate → List F → List F → Prop where
  | pad : Step .pad [] []
  | input {i} : Step (.input i) [] [one]
  | const {b} : Step (.const b) [] [one]
  | drop {p x} : Step (.drop p) [x] []
  | copy {p x} : Step (.copy p) [x] [x]
  | neg {p x} : Step (.neg p) [x] [x]
  | cmp {p q x y u v} (move : Two x y u v) : Step (.cmp p q) [x, y] [u, v]

variable {g : BGate} {xs ys : List F}

theorem Step.free (h : Step g xs ys) (hg : g.isCmp = false) :
    ys = [] ∨ (xs = [] ∧ ys = [one]) ∨ ys = xs := by
  cases h with
  | pad | drop => exact Or.inl rfl
  | input | const => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | copy | neg => exact Or.inr (Or.inr rfl)
  | cmp => contradiction

theorem Step.charged (h : Step g xs ys) (hg : g.isCmp = true) :
    ∃ x y u v, xs = [x, y] ∧ ys = [u, v] ∧ Two x y u v := by
  cases h with
  | cmp move => exact ⟨_, _, _, _, rfl, rfl, move⟩
  | _ => contradiction

#print axioms Charge.bound_two
#print axioms ideal_valid
#print axioms corrected_two
#print axioms corrected_cert
#print axioms Step.free
#print axioms Step.charged

end CCV.Lift.Scalar
