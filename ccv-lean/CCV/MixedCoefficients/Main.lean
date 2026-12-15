import CCV.MixedCoefficients.Iteration
import CCV.MixedCoefficients.PortInverse
import CCV.MixedCoefficients.Examples

namespace CCV.MixedCoefficients
open CCV.MixedSeries CCV.MixedBridge CCV.MixedTensor CCV.Model
open CCV.Congruence.Params (degree stages)

/-- A single exponent for all accepted networks, assignments, stages and
    entries. `uniformBits` itself is a computable bound, not a witness input. -/
theorem uniform_certificate : ∃ e : Nat, ∀ {n k j : Nat} (hn : 3 ≤ k+1)
    {x : Nat → Bool} {gs : List (Gate (k+1))} {s : Store (Val (k+1))},
    run x gs = some s → j ≤ stages gs → k ≤ n → gs.length ≤ n →
    let nodes := (Lift.Mixed.net x gs).rows
    let R := fractions (Congruence.Params.bits gs) j nodes (stateWords hn x gs j) (padded gs)
    let F := system hn (Slots.Mix.scale j) nodes (Congruence.state hn x gs j) (padded gs)
    let N := degree gs * (padded gs * (k+1))
    Presents N R F ∧ SmallInput N ((n+2)^e) R := by
  obtain ⟨e, he⟩ := uniformBits_poly
  refine ⟨e, ?_⟩
  intro n k j hn x gs s ok hj hk hg
  have h := certify_uniform hn ok hj hk hg
  exact ⟨h.1, widen h.2 (he n)⟩

#print axioms certify
#print axioms stage_divisors
#print axioms entryBits_poly
#print axioms entryBits_mono
#print axioms stored_state
#print axioms certify_state
#print axioms uniformBits_poly
#print axioms uniform_certificate
#print axioms fsum_eq_products
#print axioms Ports.scale_spec
#print axioms Ports.load_spec
#print axioms Ports.basis_spec
#print axioms Ports.fsum_spec
#print axioms Ports.dot_spec
#print axioms Ports.stage_reciprocals
#print axioms Ports.detD_cubic

end CCV.MixedCoefficients
