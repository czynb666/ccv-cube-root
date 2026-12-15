import CCV.MixedClear.Checks
import CCV.MixedClear.Readout

namespace CCV.MixedClear
open Sharing Series MixedSeries MixedBridge

/-- Unreduced fraction ports to the two simultaneous outputs: the common
    denominator and the complete signed coefficient system. -/
theorem clear_build : ∃ k, ∀ m n b s (p : System Port),
    let f := clearB m n b p
    let D := clearConst * rounds (n+b+2)^3
    (f s).size = clearN n b ∧ clearN n b ≤ (n+b+2)^k ∧
    ∀ v ρ d R, SmallInput n b R → Inputs v ρ s d n b p R →
      Spec v s f (clearN n b) (fun a =>
        U v ρ (s+clearN n b) (d+D) (width n b) a.1 (common n R) ∧
        MixedDag.ZSystem v ρ (s+clearN n b) (d+D) (width n b) n a.2 (integer m n R)) := by
  obtain ⟨k,hk⟩ := gate_polynomial
  refine ⟨k,?_⟩
  intro m n b s p f D
  have h : clearN n b ≤ runN n b := Nat.le_add_right _ _
  refine ⟨clear_size m n b p s, Nat.le_trans h (Nat.le_trans (Nat.le_add_left _ _) (hk n b)), ?_⟩
  intro v ρ d R hr hp
  have hd := Nat.add_le_add_left (clearD_log3 n b) d
  exact (clear_spec m hr hp).map fun _ ha =>
    ⟨ha.1.mono (Nat.le_refl _) hd,ha.2.mono (Nat.le_refl _) hd⟩

/-- The gate list and its allocation are fixed before the choice of trace,
    presentation, rational system, or any bounds on the input values. -/
theorem run_build : ∃ k, ∀ m n b s (p : System Port),
    let f := runB m n b p
    let D := runConst * rounds (n+b+2)^4
    (f s).size = runN n b ∧ runN n b ≤ (n+b+2)^k ∧
    ∀ v ρ d R F, SmallInput n b R → Presents n R F → Ordered m n F → Inputs v ρ s d n b p R →
      Spec v s f (runN n b) (fun a =>
        U v ρ (s+runN n b) (d+D) (width n b) a.1 (common n R) ∧
        MixedDag.ZVec v ρ (s+runN n b) (d+D) (width n b) n a.2 (solve m n (integer m n R))) := by
  obtain ⟨k,hk⟩ := gate_polynomial
  refine ⟨k,?_⟩
  intro m n b s p f D
  refine ⟨run_size m n b p s, Nat.le_trans (Nat.le_add_left _ _) (hk n b), ?_⟩
  intro v ρ d R F h hr ho hp
  have hd := Nat.add_le_add_left (runD_log4 n b) d
  exact (run_spec h hr ho hp).map fun _ ha =>
    ⟨ha.1.mono (Nat.le_refl _) hd,ha.2.mono (Nat.le_refl _) hd⟩

/-- A single fan-in-two DAG per shape, including the short input prefix.
    All gates have bounded depth; the same pins work for every legal tape. -/
theorem run_dag : ∃ k, ∀ m n b,
    let C := layered m n b
    let a := layeredOut m n b
    C.inputs = (n+n*n+n*n*n)*2*(b+2) ∧ C.size ≤ (n+b+2)^k ∧
    (∀ j, j < C.size → C.depth j ≤ runConst * rounds (n+b+2)^4) ∧
    DivBus C (width n b) (runD n b) a.1 ∧
    (∀ i, i < n → DivBus C (width n b) (runD n b) (a.2 i)) ∧
    ∀ R F, SmallInput n b R → Presents n R F → Ordered m n F →
      (tape n b R).length = C.inputs ∧ Answer C (tape n b R) (runD n b) m n b a R ∧
      Solution n F (decoded C (tape n b R) m n b a) := by
  obtain ⟨k,hk⟩ := layered_budget
  refine ⟨k,fun m n b => ?_⟩
  obtain ⟨hl,hs,hd⟩ := hk m n b
  obtain ⟨hz,hy⟩ := layered_buses m n b
  refine ⟨hl,hs,hd,hz,hy,?_⟩
  intro R F h hr ho
  have ha := layered_correct h hr ho
  exact ⟨(tape_length n b R).trans hl.symm,ha,ha.solution hr ho⟩

#print axioms prod_spec
#print axioms common_spec
#print axioms lane_spec
#print axioms arrays_spec
#print axioms clear_spec
#print axioms run_spec
#print axioms compile_clear
#print axioms compile_run
#print axioms Answer.solution
#print axioms clearD_log3
#print axioms runD_log4
#print axioms gate_polynomial
#print axioms clear_build
#print axioms run_build
#print axioms run_dag
#print axioms Checks.empty
#print axioms Checks.unreduced

end CCV.MixedClear
