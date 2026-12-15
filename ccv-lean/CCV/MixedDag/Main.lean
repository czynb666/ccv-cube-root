import CCV.MixedDag.Allocation
import CCV.MixedDag.Arbitrary
import CCV.MixedDag.Layered
import CCV.MixedDag.Checks

namespace CCV.MixedDag
open Sharing Series MixedSeries

/-- A composable suffix: the only numerical side conditions concern input
    data and masked iterates. `p` contains addresses, not integer constants. -/
theorem solve_build : ∃ k, ∀ m n H b (p : System Bus),
    let f := compactB m n H p
    (f b).size = solveN n H ∧ solveN n H ≤ (n+H+2)^k ∧
    ∀ v ρ d F, Bounds m n H F → ZSystem v ρ b d (H+2) n p F →
      Spec v b f (solveN n H) (fun y => ZVec v ρ (b+solveN n H)
        (d+depthConst * rounds (n+H+2)^4) (H+2) n y (solve m n F)) := by
  obtain ⟨k,hk⟩ := graph_polynomial
  refine ⟨k, ?_⟩
  intro m n H b p f
  have hs := hk m n H
  rw [(graph_size m n H).2] at hs
  refine ⟨compactB_size m n H p b, Nat.le_trans (Nat.le_add_left _ _) hs, ?_⟩
  intro v ρ d F h hp
  exact (compact_spec h hp).map fun _ hy =>
    hy.mono (Nat.le_refl _) (Nat.add_le_add_left (solveD_log4 n H) d)

/-- One bounded fan-in DAG per shape, with a physical depth bound on every
    gate and a two's-complement decoding theorem for each output word. -/
theorem solve_dag : ∃ k, ∀ m n H,
    let C := layered m n H
    C.inputs = (n + n*n + n*n*n) * (H+2) ∧ C.size ≤ (n+H+2)^k ∧
    (∀ g, g < C.size → C.depth g ≤ depthConst * rounds (n+H+2)^4) ∧
    (∀ i, i < n → DivBus C (H+2) (solveD n H) (layeredOut m n H i)) ∧
    ∀ F, Bounds m n H F → (tape n H F).length = C.inputs ∧
      ∀ i, i < n → signedAt C (tape n H F) (H+2) (layeredOut m n H i) = solve m n F i := by
  obtain ⟨k,hk⟩ := layered_budget
  refine ⟨k, ?_⟩
  intro m n H C
  obtain ⟨hl,hs,hd⟩ := hk m n H
  exact ⟨hl,hs,hd,fun _ hi => layered_bus m H hi,fun F h =>
    ⟨(tape_length n H F).trans hl.symm,fun i hi => (layered_correct h i hi).value⟩⟩

#print axioms SmallSystem.matrix_bound
#print axioms pass_fits
#print axioms arbitrary_double
#print axioms arbitrary_linear
#print axioms solve_spec
#print axioms compact_spec
#print axioms compile_compact
#print axioms compact_then
#print axioms solveB_size
#print axioms solveN_poly
#print axioms workWidth_dot_bound
#print axioms solveD_log4
#print axioms family_depth
#print axioms solve_build
#print axioms solve_dag

end CCV.MixedDag
