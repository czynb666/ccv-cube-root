import CCV.MixedInput.Base

namespace CCV.MixedInput
open Model Encoding.Extra.Mixed

variable {n N i p q : Nat} {ds : Rows n N} {gs : List (Gate N)} {g : Gate N}

private theorem alias_lt (hl : LinearRows ds) (hp : p < 2*n)
    (e : (List.ofFn ds)[p / 2]? = some g) (hc : copyRef p g = some q) :
    q < 2 * (p / 2) := by
  have hq : q ∈ g.refs := by
    cases g <;> simp [copyRef] at hc
    simpa [Gate.refs] using hc.2.symm
  rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega), List.getElem_ofFn,
    Option.some.injEq] at e
  exact (hl ⟨p / 2, by omega⟩).1.2 q (e.symm ▸ hq)

private theorem alias_le (hl : LinearRows ds) (p : Nat) : hop (List.ofFn ds) p ≤ p := by
  by_cases hp : p < 2*n
  · obtain ⟨g, e⟩ : ∃ g, (List.ofFn ds)[p / 2]? = some g :=
      ⟨_, List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega)⟩
    rw [hop, e, Option.bind_some]
    cases hc : copyRef p g with
    | none => exact Nat.le_refl _
    | some q =>
      have := alias_lt hl hp e hc
      rw [Option.getD_some]
      omega
  · rw [hop, List.getElem?_eq_none (by rw [List.length_ofFn]; omega)]
    exact Nat.le_refl _

theorem hop_closed (hl : LinearRows ds) : RowLayout.Closed (2*n) (hop (List.ofFn ds)) :=
  fun p hp => Nat.lt_of_le_of_lt (alias_le hl p) hp

private theorem jump_stays {f : Nat → Nat} (h : f p = p) (k : Nat) :
    RowLayout.jump k f p = p := by
  induction k with
  | zero => exact h
  | succ k ih => simp only [RowLayout.jump, ih]

/-- A nonterminal result accounts for a strict decrease at every step. -/
private theorem jump_drop {f : Nat → Nat} (h : ∀ j, f j ≤ j) (k p : Nat)
    (hne : f (RowLayout.jump k f p) ≠ RowLayout.jump k f p) :
    RowLayout.jump k f p + 2^k ≤ p := by
  induction k generalizing p with
  | zero =>
    rw [RowLayout.jump, Nat.pow_zero]
    exact Nat.lt_of_le_of_ne (h p) (fun he => hne (congrArg f he))
  | succ k ih =>
    simp only [RowLayout.jump] at hne ⊢
    have h₁ := ih p (fun he => hne (by rw [jump_stays he k]; exact he))
    have h₂ := ih (RowLayout.jump k f p) hne
    rw [Nat.pow_succ]
    omega

theorem hop_terminal (m : Nat) (hl : LinearRows ds) (hp : p < 2*n) :
    let q := RowLayout.jump (size m n N) (hop (List.ofFn ds)) p
    q < 2*n ∧ hop (List.ofFn ds) q = q := by
  refine ⟨RowLayout.closed_jump (hop_closed hl) _ p hp, ?_⟩
  apply Decidable.byContradiction
  intro h
  have := jump_drop (alias_le hl) (size m n N) p h
  have := (size_bounds m n N).1
  omega

private theorem archive_fold (gs : List (Gate N)) (s : Store Kind) :
    (gs.foldl extendKinds s).time = s.time + gs.length ∧
    ∀ p, p < 2*s.time → (gs.foldl extendKinds s).out p = s.out p := by
  induction gs generalizing s with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons g gs ih =>
    obtain ⟨ht, ho⟩ := ih (extendKinds s g)
    rw [List.foldl_cons, ht]
    refine ⟨by simp [extendKinds, Nat.add_assoc, Nat.add_comm 1], ?_⟩
    intro p hp
    exact (ho p (by simp [extendKinds]; omega)).trans (s.push_old _ _ hp)

private theorem archive_time (gs : List (Gate N)) : (kindsOf gs).time = gs.length := by
  simpa [kindsOf, Store.empty] using (archive_fold gs Store.empty).1

/-- Even a malformed suffix leaves all earlier slots, including empty ones, intact. -/
theorem kind_prefix (hi : i ≤ gs.length) (hp : p < 2*i) :
    (kindsOf gs).out p = (kindsOf (gs.take i)).out p := by
  have h := (archive_fold (gs.drop i) (kindsOf (gs.take i))).2 p
  rw [archive_time, List.length_take, Nat.min_eq_left hi, kindsOf, ← List.foldl_append,
    List.take_append_drop] at h
  exact h hp

private theorem kind_snoc (ys : List (Gate N)) (g : Gate N) (hp : p / 2 = ys.length) :
    (kindsOf (ys ++ [g])).out p =
      match copyRef p g with
      | some q => (kindsOf ys).out q
      | none => directKind p g := by
  have hs : kindsOf (ys ++ [g]) = extendKinds (kindsOf ys) g := by
    rw [kindsOf, List.foldl_append]; rfl
  have hl : p = 2 * ys.length ↔ p % 2 = 0 := by omega
  have hr : p = 2 * ys.length + 1 ↔ p % 2 ≠ 0 := by omega
  rw [hs, extendKinds, Store.push]
  simp only [archive_time, hl, hr]
  by_cases he : p % 2 = 0 <;> cases g <;> simp [he, copyRef, directKind, Gate.outputs]

theorem kind_row (e : gs[p / 2]? = some g) :
    (kindsOf gs).out p =
      match copyRef p g with
      | some q => (kindsOf (gs.take (p / 2))).out q
      | none => directKind p g := by
  have hi := (List.getElem?_eq_some_iff.mp e).1
  have ht : p / 2 = (gs.take (p / 2)).length := by
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  rw [kind_prefix (i := p / 2 + 1) hi (by omega), List.take_add_one, e,
    Option.toList_some, kind_snoc _ g ht]

theorem kind_terminal (hl : LinearRows ds) (hp : p < 2*n) (hf : hop (List.ofFn ds) p = p)
    (e : (List.ofFn ds)[p / 2]? = some g) : (kindsOf (List.ofFn ds)).out p = directKind p g := by
  rw [kind_row e]
  cases hc : copyRef p g with
  | none => rfl
  | some q =>
    rw [hop, e, Option.bind_some, hc, Option.getD_some] at hf
    have := alias_lt hl hp e hc
    omega

private theorem kind_hop (hl : LinearRows ds) (p : Nat) :
    (kindsOf (List.ofFn ds)).out p = (kindsOf (List.ofFn ds)).out (hop (List.ofFn ds) p) := by
  cases e : (List.ofFn ds)[p / 2]? with
  | none => simp [hop, e]
  | some g =>
    rw [hop, e, Option.bind_some]
    cases hc : copyRef p g with
    | none => rfl
    | some q =>
      rw [kind_row e, hc]
      have hi := (List.getElem?_eq_some_iff.mp e).1
      have hp : p < 2*n := by rw [List.length_ofFn] at hi; omega
      exact (kind_prefix (Nat.le_of_lt hi) (alias_lt hl hp e hc)).symm

theorem kind_jump (hl : LinearRows ds) (k p : Nat) :
    (kindsOf (List.ofFn ds)).out p =
      (kindsOf (List.ofFn ds)).out (RowLayout.jump k (hop (List.ofFn ds)) p) := by
  induction k generalizing p with
  | zero => exact kind_hop hl p
  | succ k ih => exact (ih p).trans (ih _)

theorem slots_iff (hl : LinearRows ds) :
    SlotKinds ds ↔ ∀ i, (ds i).inputsOK (kindsOf (List.ofFn ds)).out := by
  unfold SlotKinds Gate.inputsOK
  apply forall_congr'
  intro i
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  rw [kind_prefix (gs := List.ofFn ds) (by rw [List.length_ofFn]; exact Nat.le_of_lt i.isLt)
    ((hl i).1.2 p hp)]

#print axioms hop_closed
#print axioms hop_terminal
#print axioms kind_prefix
#print axioms kind_row
#print axioms kind_terminal
#print axioms kind_jump
#print axioms slots_iff

end CCV.MixedInput
