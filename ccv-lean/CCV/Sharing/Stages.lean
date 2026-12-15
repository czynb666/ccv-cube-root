import CCV.Sharing.Rules

namespace CCV.Sharing

variable {α : Type} {p : Nat → Build α} {v : Trace} {b k n : Nat}

theorem Reads.lane (e : Reads v b (parB k n p b) (k*n)) {i : Nat} (hi : i < k) :
    Reads v (b+i*n) (p i (b+i*n)) n := by
  intro j _ hj
  have h := e (i*n+j) (lane_bound hi hj) (lane_bound hi hj)
  have a : (i*n+j)/n = i ∧ (i*n+j)%n = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hj),
      Nat.div_eq_of_lt hj, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj, Nat.zero_add]
    exact ⟨rfl, rfl⟩
  simpa only [parB, a.1, a.2, ← Nat.add_assoc] using h

/-- The same constant-stride layout as `parB`, with sequential dependencies.
    A step can refer to any earlier stage. Nothing charges for the number of uses. -/
theorem Spec.stages (I : Nat → Prop) (init : I 0)
    (step : ∀ i, i < k → I i → Spec v (b+i*n) (p i) n (fun _ => I (i+1))) :
    Spec v b (parB k n p) (k*n) (fun _ => I k) := by
  intro e
  have inv (i : Nat) (hi : i ≤ k) : I i := by
    induction i with
    | zero => exact init
    | succ i ih => exact (step i hi (ih (by omega)) (e.lane hi)).2.2
  have all := Spec.par (v := v) (b := b) (n := n) (p := p) (k := k)
    (fun i _ => I (i+1)) (fun i hi => step i hi (inv i (Nat.le_of_lt hi))) e
  exact ⟨all.1, all.2.1, inv _ (Nat.le_refl _)⟩

#print axioms Spec.stages

end CCV.Sharing
