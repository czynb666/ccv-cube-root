import CCV.Prefix.Evolution
import CCV.Prefix.Span

namespace CCV.Prefix

/-- All live prefixes and all archived entries are controlled by one history
with the two stated budgets, including the case of no paid operation. -/
theorem Trace.historical_bound {M k n m : Nat} {xs past : List Nat}
    (tr : Trace M k xs past) (count : k ≤ n) (scale : 4096*n^3 ≤ M) (hnm : n ≤ m^3) :
    ∃ H : Nat → Nat, Variance.Run H (27*n*M^2) (432*n*M^4) ∧
      (∀ i, top xs i ≤ H i ∧ H i ≤ i * H 1) ∧ (∀ a ∈ past, a ≤ H 1) ∧
      H 1 ^ 3 ≤ (240*M)^3*n ∧ H 1 ≤ 240*M*m := by
  obtain ⟨H, run, live, saved⟩ := tr.budget count scale
  exact ⟨H, run, fun i => ⟨live i, run.linear i⟩, saved,
    run.cube_bound (Nat.le_refl _) (Nat.le_refl _),
    run.height_le hnm (Nat.le_refl _) (Nat.le_refl _)⟩

#print axioms transfer_energy
#print axioms bump_energy
#print axioms contact_update
#print axioms Charge.advance
#print axioms Trace.budget
#print axioms Trace.historical_bound
#print axioms Trace.readout
#print axioms slots_peak

end CCV.Prefix
