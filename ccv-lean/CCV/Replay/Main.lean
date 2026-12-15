import CCV.Replay.Gen
import CCV.Replay.Chain

namespace CCV.Replay

namespace GenExample

theorem implemented (h : Nat) : Implements machine (params h) (tree h) (h + 1) (h + 1) :=
  ⟨(fits h).1, (fits h).2, realizes h⟩

def runRoot (h : Nat) (x : List Bool) : Option Bool :=
  solve machine (params h) x (word (h + 1) (root h)) ((implemented h).terminates x (root_lt h))

theorem runRoot_eq (h : Nat) (x : List Bool) : runRoot h x = some (reduce (op h) x h 0) := by
  unfold runRoot
  rw [(implemented h).solve_eq x (root_lt h), (root_spec h x).2]

/-- The end-to-end peak is exact for all heights, including the single
    input case. Here `h` is the base-two logarithm of the input count. -/
theorem root_peak (h : Nat) (x : List Bool) :
    let r := word (h + 1) (root h)
    let s := initial machine r
    ∃ t, Run.iter (step (params h) x) s t = some (final machine r (reduce (op h) x h 0)) ∧
      Run.peak (step (params h) x) cost s t = 6 * h + 2 ∧
      workBits (params h) x s t ≤ 54 * h + 34 := by
  intro r s
  obtain ⟨t, ht, lo, hi⟩ := (implemented h).peak_bounds x (root_lt h)
  rw [(root_spec h x).2] at ht
  rw [(root_spec h x).1] at lo hi
  have he : Run.peak (step (params h) x) cost s t = 6 * h + 2 := by unfold s r; omega
  exact ⟨t, ht, he, Nat.le_trans (workBits_le _ _ _ _) (by omega)⟩

end GenExample

def Chain.runRoot (n : Nat) (x : List Bool) : Option Bool :=
  solve Chain.machine (parameter n) x (word (sizeBits n) n)
    ((Chain.implemented n).terminates x (i := n) (Nat.lt_succ_self _))

theorem Chain.runRoot_eq (n : Nat) (x : List Bool) : Chain.runRoot n x = some (x[0]?.getD false) := by
  unfold Chain.runRoot
  rw [(Chain.implemented n).solve_eq x (i := n) (Nat.lt_succ_self _),
    (Dag.tied_spec n x (Nat.le_refl n)).2.1]

-- Executable smoke checks; the proofs above do not use the evaluator as an oracle.
#eval [GenExample.runRoot 0 [true], GenExample.runRoot 1 [true, false],
  GenExample.runRoot 1 [true, true], GenExample.runRoot 2 [false, false, false, true],
  GenExample.runRoot 2 [false, false, false, false], Chain.runRoot 4 [true], Chain.runRoot 4 [false]]

#print axioms Implements.execute
#print axioms Implements.peak_bounds
#print axioms Implements.tapes
#print axioms Implements.finite_run
#print axioms LogUniform.evaluate
#print axioms LogUniform.solve_eq
#print axioms GenExample.runRoot_eq
#print axioms GenExample.root_peak
#print axioms Chain.runRoot_eq
#print axioms Chain.exact_peak

end CCV.Replay
