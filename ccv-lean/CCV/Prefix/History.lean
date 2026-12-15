import CCV.Prefix.Budget

namespace CCV.Prefix

/-- The indices are paid count, live occurrences and archived outputs. A free
replacement covers a permutation, dropping entries and loading zero exponents. -/
inductive Trace (M : Nat) : Nat → List Nat → List Nat → Prop where
  | start : Trace M 0 [] []
  | freePart {k : Nat} {before past xs U ys after : List Nat} :
      Trace M k before past → before.Perm (xs ++ U) → (∀ i, top ys i ≤ top xs i) →
      after.Perm (U ++ ys) → Trace M k after (past ++ ys)
  | pay {k : Nat} {before past xs U ys after : List Nat} :
      Trace M k before past → before.Perm (xs ++ U) → Charge M xs ys →
      after.Perm (U ++ ys) → Trace M (k+1) after (past ++ ys)

variable {M k n : Nat} {before after past xs ys U : List Nat}

theorem Trace.free (tr : Trace M k xs past) (dom : ∀ i, top ys i ≤ top xs i) :
    Trace M k ys (past ++ ys) :=
  .freePart (U := []) tr (by simp) dom (.refl _)

theorem Trace.load (tr : Trace M k xs past) (r : Nat) :
    Trace M k (xs ++ List.replicate r 0) (past ++ List.replicate r 0) :=
  .freePart (xs := []) (U := xs) tr (.refl _) (fun i => by simp [top_replicate_zero]) (.refl _)

theorem Trace.discard (tr : Trace M k before past) (split : before.Perm (xs ++ U)) :
    Trace M k U past := by
  simpa using Trace.freePart (ys := []) (after := U) tr split (fun _ => by simp) (by simp)

private theorem finish {H : Nat → Nat} (bound : ∀ a ∈ past, a ≤ H 1)
    (put : after.Perm (U ++ ys)) (dom : ∀ i, top (ys ++ U) i ≤ H i) :
    (∀ i, top after i ≤ H i) ∧ (∀ a ∈ past ++ ys, a ≤ H 1) := by
  constructor
  · intro i; rw [top_perm put, top_append_comm]; exact dom i
  · intro a ha
    rcases List.mem_append.mp ha with hp | hy
    · exact bound a hp
    · exact Nat.le_trans (le_top_one (List.mem_append.mpr (.inl hy))) (dom 1)

/-- At the next gate the selected entries come from the actual table. Only H
survives from the auxiliary tables, and bounds both live and consumed outputs. -/
theorem Trace.account (tr : Trace M k xs past) (scale : 4096*k^3 ≤ M) :
    ∃ H : Nat → Nat, Variance.Run H (27*k*M^2) (432*k*M^4) ∧ H 1 ≤ 8*M*k ∧
      (∀ i, top xs i ≤ H i) ∧ (∀ a ∈ past, a ≤ H 1) := by
  induction tr with
  | start =>
    refine ⟨fun _ => 0, ?_, by simp, fun _ => by simp, by simp⟩
    simpa using Variance.Run.start
  | @freePart k before past xs U ys after _ split dom put ih =>
    obtain ⟨H, run, height, old, bound⟩ := ih scale
    refine ⟨H, run, height, finish bound put ?_⟩
    intro i
    have h := old i
    rw [top_perm split] at h
    exact Nat.le_trans (top_append_mono dom U i) h
  | @pay k before past xs U ys after _ split pay put ih =>
    have prev := Nat.le_trans (Nat.mul_le_mul_left 4096
      (Nat.pow_le_pow_left (Nat.le_succ k) 3)) scale
    obtain ⟨H, run, height, old, bound⟩ := ih prev
    obtain ⟨J, next, grows, high, dom⟩ := pay.advance U run (by
      intro i; rw [← top_perm split]; exact old i) height scale
    refine ⟨J, ?_, high, finish (fun a ha => Nat.le_trans (bound a ha) (grows 1)) put dom⟩
    simpa only [Nat.mul_succ, Nat.add_mul] using next

theorem Trace.run (tr : Trace M k xs past) (scale : 4096*k^3 ≤ M) :
    ∃ H : Nat → Nat, Variance.Run H (27*k*M^2) (432*k*M^4) ∧
      (∀ i, top xs i ≤ H i) ∧ (∀ a ∈ past, a ≤ H 1) := by
  obtain ⟨H, hist, _, rest⟩ := tr.account scale
  exact ⟨H, hist, rest⟩

theorem Trace.budget (tr : Trace M k xs past) (count : k ≤ n) (scale : 4096*n^3 ≤ M) :
    ∃ H : Nat → Nat, Variance.Run H (27*n*M^2) (432*n*M^4) ∧
      (∀ i, top xs i ≤ H i) ∧ (∀ a ∈ past, a ≤ H 1) := by
  have small := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left count 3)) scale
  obtain ⟨H, hist, rest⟩ := tr.run small
  exact ⟨H, hist.weaken (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ count))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ count)), rest⟩

#print axioms Trace.free
#print axioms Trace.load
#print axioms Trace.discard
#print axioms Trace.account
#print axioms Trace.run
#print axioms Trace.budget

end CCV.Prefix
