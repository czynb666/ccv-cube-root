import CCV.Prefix.Basic

namespace CCV.Prefix

theorem top_perm {xs ys : List Nat} (h : xs.Perm ys) (i : Nat) : top xs i = top ys i := by
  induction h generalizing i with
  | nil => rfl
  | cons x _ ih =>
    cases i with
    | zero => simp
    | succ i => rw [top_cons, top_cons, ih i, ih (i + 1)]
  | swap x y xs =>
    -- At rank one only singletons fit; at higher ranks both heads may be used.
    match i with
    | 0 => simp
    | 1 => simp only [top_cons, top_zero]; omega
    | i + 2 => simp only [top_cons]; omega
  | trans _ _ ih₁ ih₂ => exact (ih₁ i).trans (ih₂ i)

theorem top_append_comm (xs ys : List Nat) (i : Nat) : top (xs ++ ys) i = top (ys ++ xs) i :=
  top_perm List.perm_append_comm i

/-- Reinsert the unchanged entries without fixing how many belong to the top ranks. -/
theorem top_append_mono {xs ys : List Nat} (h : ∀ i, top xs i ≤ top ys i) (U : List Nat)
    (i : Nat) : top (xs ++ U) i ≤ top (ys ++ U) i := by
  rw [top_append_comm xs, top_append_comm ys]
  induction U generalizing i with
  | nil => exact h i
  | cons u U ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [List.cons_append, List.cons_append, top_cons, top_cons]
      exact Nat.max_le.mpr ⟨Nat.le_trans (ih (i + 1)) (Nat.le_max_left _ _),
        Nat.le_trans (Nat.add_le_add_left (ih i) u) (Nat.le_max_right _ _)⟩

/-- The recursive maximum is attained by selecting actual occurrences. -/
theorem exists_sublist_top (ys : List Nat) (i : Nat) :
    ∃ xs : List Nat, xs.Sublist ys ∧ xs.length ≤ i ∧ xs.sum = top ys i := by
  induction ys generalizing i with
  | nil => exact ⟨[], .slnil, Nat.zero_le _, by simp⟩
  | cons y ys ih =>
    cases i with
    | zero => exact ⟨[], by simp, Nat.le_refl _, by simp⟩
    | succ i =>
      rw [top_cons]
      rcases Nat.le_total (top ys (i + 1)) (y + top ys i) with h | h
      · obtain ⟨xs, hs, hi, he⟩ := ih i
        exact ⟨y :: xs, .cons_cons y hs, Nat.succ_le_succ hi,
          by rw [List.sum_cons, he, Nat.max_eq_right h]⟩
      · obtain ⟨xs, hs, hi, he⟩ := ih (i + 1)
        exact ⟨xs, .cons y hs, hi, he.trans (Nat.max_eq_left h).symm⟩

theorem sum_le_top_sublist {xs ys : List Nat} {i : Nat} (h : xs.Sublist ys)
    (hi : xs.length ≤ i) : xs.sum ≤ top ys i := by
  induction h generalizing i with
  | slnil => simp
  | cons x _ ih =>
    cases i with
    | zero => simpa using ih hi
    | succ i => rw [top_cons]; exact Nat.le_trans (ih hi) (Nat.le_max_left _ _)
  | cons_cons x _ ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      rw [List.sum_cons, top_cons]
      exact Nat.le_trans (Nat.add_le_add_left (ih (Nat.le_of_succ_le_succ hi)) x)
        (Nat.le_max_right _ _)

theorem sum_le_top_append (xs U : List Nat) : xs.sum ≤ top (xs ++ U) xs.length :=
  sum_le_top_sublist (List.sublist_append_left xs U) (Nat.le_refl _)

/-- Deleting occurrences, including repeated values, cannot raise a partial sum. -/
theorem top_sublist {xs ys : List Nat} (h : xs.Sublist ys) (i : Nat) : top xs i ≤ top ys i := by
  obtain ⟨zs, hs, hi, he⟩ := exists_sublist_top xs i
  rw [← he]
  exact sum_le_top_sublist (hs.trans h) hi

theorem top_discard (xs U : List Nat) (i : Nat) : top U i ≤ top (xs ++ U) i :=
  top_append_mono (xs := []) (ys := xs) (fun j => by simp) U i

theorem top_replicate_zero (n i : Nat) : top (List.replicate n 0) i = 0 := by
  induction n generalizing i with
  | zero => simp
  | succ n ih => cases i <;> simp [List.replicate_succ, top_cons, ih]

theorem top_zeros_append (n : Nat) (U : List Nat) (i : Nat) :
    top (List.replicate n 0 ++ U) i = top U i := by
  apply Nat.le_antisymm _ (top_discard _ _ _)
  exact top_append_mono (ys := []) (fun j => by simp [top_replicate_zero]) U i

theorem top_append_zeros (xs : List Nat) (n i : Nat) :
    top (xs ++ List.replicate n 0) i = top xs i :=
  (top_append_comm _ _ i).trans (top_zeros_append n xs i)

/-- Only the selected occurrences receive the final two units. -/
theorem top_bump (xs U : List Nat) (i : Nat) :
    top (xs.map (· + 2) ++ U) i ≤ top (xs ++ U) i + 2 * xs.length := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.map_cons, List.cons_append, top_cons, List.length_cons]
      have hskip := ih (i + 1)
      have htake := ih i
      omega

#print axioms top_perm
#print axioms top_append_comm
#print axioms top_append_mono
#print axioms exists_sublist_top
#print axioms sum_le_top_sublist
#print axioms sum_le_top_append
#print axioms top_sublist
#print axioms top_discard
#print axioms top_replicate_zero
#print axioms top_zeros_append
#print axioms top_append_zeros
#print axioms top_bump

end CCV.Prefix
