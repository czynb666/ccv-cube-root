import CCV.Prefix.Rank
import CCV.Variance.Bridge

namespace CCV.Prefix

theorem history_top (xs : List Nat) : Variance.History (top xs) := by
  refine ⟨top_zero xs, fun i => top_mono xs (Nat.le_succ i), xs.sum, fun i => ?_⟩
  exact Nat.le_trans (top_mono xs (Nat.le_max_left i xs.length))
    (Nat.le_of_eq (top_eq_sum xs (Nat.le_max_right i xs.length)))

/-- Only a new record at rank i must match this table. Neither neighbor need do so. -/
theorem contact_update (H : Nat → Nat) (xs : List Nat) :
    Variance.Contact H (update H xs) (gap xs) :=
  Variance.Contact.of_max (F := top xs) (fun _ => rfl) (mul_rank_le xs)

theorem cost_eq_energy (H : Nat → Nat) (xs : List Nat) (p k : Nat) :
    Variance.cost H (update H xs) (gap xs) p k = energy H xs p k := by
  unfold Variance.cost energy
  induction k with
  | zero => rfl
  | succ k ih => rw [Variance.sum1, psum, ih]; rfl

theorem step_update {H : Nat → Nat} {xs : List Nat} {u v : Nat}
    (hist : Variance.History H)
    (bounds : ∀ k, energy H xs 1 k ≤ u ∧ energy H xs 3 k ≤ v) :
    Variance.Step H (update H xs) u v := by
  refine ⟨hist.of_max (history_top xs) (fun _ => rfl), gap xs, contact_update H xs, ?_, ?_⟩
  · intro k; rw [cost_eq_energy]; exact (bounds k).1
  · intro k; rw [cost_eq_energy]; exact (bounds k).2

#print axioms history_top
#print axioms contact_update
#print axioms cost_eq_energy
#print axioms step_update

end CCV.Prefix
