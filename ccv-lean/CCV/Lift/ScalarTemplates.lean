import CCV.Lift.Syntax

namespace CCV.Lift.Scalar

open CCV.Model

/-- Two sources, one reciprocal operation and one arithmetic mean. -/
def lang : Lang := ⟨Bool, Unit, Unit⟩

def meetExpr (p q : Nat) : Expr lang :=
  .bin () (.un () (.bin () (.un () (.port p)) (.un () (.port q)))) (.src false)

def joinExpr (p q : Nat) : Expr lang :=
  .un () (.bin () (.un () (.bin () (.port p) (.port q))) (.src false))

/-- The two occurrences of each comparator input are arithmetic sharing,
not extra consumptions. Copy is just a new name for an existing row. -/
def emit (x : Nat → Bool) : BGate → Block lang
  | .pad | .drop _ => (none, none)
  | .input i => (some (.src (x i)), none)
  | .const b => (some (.src b), none)
  | .copy p => (some (.port p), none)
  | .neg p => (some (.un () (.port p)), none)
  | .cmp p q => (some (meetExpr p q), some (joinExpr p q))

theorem size_eq (x : Nat → Bool) (g : BGate) : Block.size (emit x g) =
    match g with
    | .pad | .drop _ | .copy _ => 0
    | .input _ | .const _ | .neg _ => 1
    | .cmp _ _ => 11 := by
  cases g <;> rfl

theorem size_le (x : Nat → Bool) (g : BGate) : Block.size (emit x g) ≤ 11 := by
  rw [size_eq]
  split <;> decide

theorem refs_eq (x : Nat → Bool) (g : BGate) : Block.refs (emit x g) =
    match g with
    | .pad | .drop _ | .input _ | .const _ => []
    | .copy p | .neg p => [p]
    | .cmp p q => [p, q, p, q] := by
  cases g <;> rfl

theorem «scoped» (x : Nat → Bool) : Scoped (boolean x) (emit x) := by
  intro g p
  cases g with
  | drop _ => intro h; cases h
  | cmp a b =>
    change p ∈ [a, b] ++ [a, b] → p ∈ [a, b]
    exact fun h => (List.mem_append.mp h).elim id id
  | _ => exact id

#print axioms size_eq
#print axioms size_le
#print axioms refs_eq
#print axioms «scoped»

end CCV.Lift.Scalar
