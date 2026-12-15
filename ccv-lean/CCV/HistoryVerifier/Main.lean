import CCV.HistoryVerifier.BooleanHistory
import CCV.HistoryVerifier.MixedHistory
import CCV.HistoryVerifier.ParamHead

/-!
`cor:history`, at fixed padded shapes. The two more general `canonical`
theorems also give executable `solve` equations for separately supplied
record and external-bit lengths. `Measured` specifies an actual terminal
`Replay.Run.iter`, its peak, and the sum of per-track historical maxima.
The server programs, clock, enumerator and finite transition table are
fixed before the input. There is no time or circuit-depth estimate here.
-/

namespace CCV.HistoryVerifier
open Replay

/-- Boolean comparison descriptions. Both dimensions are prescribed by
    the fixed constant `c` and input length, not by a candidate. -/
theorem boolean_history (M : Machine) (g : Gen) (c k : Nat) (hk : 1 ≤ k) :
    ∃ K, ∀ (x : List Bool) (p U : Nat),
      let T := x.length^k
      let P := c*(T+1)
      let w := Boolean.fieldWidth P P
      let e := Boolean.simulation M g x k p U w P P
      e.Promise (Boolean.legal w P) → ∀ (t : Fin (T+1)) (q : Bit M T),
      e.Measured t q (K * order T p U 3) := by
  obtain ⟨K, h⟩ := Boolean.canonical M g c
  refine ⟨K, ?_⟩
  intro x p U T P w e ok t q
  exact (h x k p U P P hk (Nat.le_refl _) (Nat.le_refl _) ok t q).2

/-- Mixed comparison descriptions with a fixed alphabet of `a+1` atoms.
    `e,d` select two uniform compiled controls, not input-dependent advice.
    The witness premise uses the original supplier and consuming semantics,
    with no implementation, termination or verification hypothesis. -/
theorem verifiable_descriptions (M : Machine) (g : Gen) (c k a : Nat)
    (hk : 1 ≤ k) (hn : 3 ≤ a+1) :
    ∃ e d K, ∀ (x : List Bool) (p U : Nat),
      let T := x.length^k
      let P := c*(T+1)
      Mixed.supply M g x k p U P P a → ∀ (t : Fin (T+1)) (q : Bit M T),
      (Mixed.simulation e d M g x k p U P P a).Measured t q (K * order T p U 4) := by
  obtain ⟨e, d, K, hi, h⟩ := Mixed.canonical M g c a hn
  refine ⟨e, d, K, ?_⟩
  intro x p U T P ok t q
  exact (h x k p U P P hk (Nat.le_refl _) (Nat.le_refl _) ok t q).2

#print axioms check_iff
#print axioms checked_halted
#print axioms lastWrite_correct
#print axioms Clock.query_repeat
#print axioms Clock.query_workspace
#print axioms ParamHead.correspondence
#print axioms Virtual.run
#print axioms Verify.cells_run
#print axioms Verify.one_run
#print axioms Instance.search_run
#print axioms Instance.solve_spec
#print axioms Instance.history_of_device
#print axioms Boolean.canonical
#print axioms Mixed.canonical
#print axioms boolean_history
#print axioms verifiable_descriptions

end CCV.HistoryVerifier
