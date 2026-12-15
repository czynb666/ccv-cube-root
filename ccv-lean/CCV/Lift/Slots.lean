import CCV.Lift.History

namespace CCV.Lift

variable {γ δ S : Type}

/-- The slot process forgets instructions and addresses; the remaining
Boolean label records exactly which steps count against the budget. -/
inductive Move (Small : List S → Prop) (Paid : List S → List S → Prop) :
    Bool → List S → List S → Prop where
  | source {xs} : Small xs → Move Small Paid false [] xs
  | discard {xs} : Move Small Paid false xs []
  | perm {xs ys} : ys.Perm xs → Move Small Paid false xs ys
  | pay {xs ys} : Paid xs ys → Move Small Paid true xs ys

theorem Evolution.project {T : γ → List S → List S → Prop} {U : δ → List S → List S → Prop}
    {gs : List γ} {now past : List S} (e : Evolution T gs now past) (f : γ → δ)
    (map : ∀ g xs ys, T g xs ys → U (f g) xs ys) : Evolution U (gs.map f) now past := by
  induction e with
  | empty => exact .empty
  | snoc _ take step put ih =>
    rw [List.map_append, List.map_singleton]
    exact .snoc ih take (map _ _ _ step) put

theorem fee_count (gs : List γ) (fee : γ → Bool) :
    (gs.map fee).countP id = gs.countP fee := by
  induction gs with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.countP_cons, id_eq, ih]

/-- A peak lemma is about address-free list replacement alone. In particular
it is independent of the source language, assignment and numerical evaluator. -/
def Peak (U : Bool → List S → List S → Prop) (n : Nat) (good : S → Prop) : Prop :=
  ∀ fees now past, Evolution U fees now past → fees.countP id ≤ n → ∀ a ∈ past, good a

/-- A monotone invariant is charged only on paid replacements. Free moves
can introduce small entries, discard entries and change the ordering. -/
theorem Move.invariant {Small : List S → Prop} {Paid : List S → List S → Prop}
    {fees : List Bool} {now past : List S} (e : Evolution (Move Small Paid) fees now past)
    (good : Nat → S → Prop)
    (mono : ∀ {m n a}, m ≤ n → good m a → good n a)
    (source : ∀ {xs}, Small xs → ∀ a ∈ xs, good 0 a)
    (advance : ∀ {n xs ys}, Paid xs ys → (∀ a ∈ xs, good n a) → ∀ a ∈ ys, good (n+1) a) :
    ∀ a ∈ now ++ past, good (fees.countP id) a := by
  induction e with
  | empty => simp
  | @snoc gs b before past xs rest ys after _ take step put ih =>
    have tab : ∀ a ∈ xs, good (gs.countP id) a := fun a ha =>
      ih a (List.mem_append_left _ (take.mem_iff.mpr (List.mem_append_left _ ha)))
    rw [List.countP_append]
    have fresh : ∀ a ∈ ys, good (gs.countP id + [b].countP id) a := by
      cases step with
      | source h => exact fun a ha => mono (Nat.zero_le _) (source h a ha)
      | discard => simp
      | perm perm => exact fun a ha => tab a (perm.mem_iff.mp ha)
      | pay h => exact advance h tab
    have kept : ∀ a ∈ before ++ past, good (gs.countP id + [b].countP id) a :=
      fun a ha => mono (Nat.le_add_right _ _) (ih a ha)
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · rcases List.mem_append.mp (put.mem_iff.mp h) with hr | hy
      · exact kept a (List.mem_append_left _ (take.mem_iff.mpr (List.mem_append_right _ hr)))
      · exact fresh a hy
    · rcases List.mem_append.mp h with hp | hy
      · exact kept a (List.mem_append_right _ hp)
      · exact fresh a hy

#print axioms Evolution.project
#print axioms fee_count
#print axioms Move.invariant

end CCV.Lift
