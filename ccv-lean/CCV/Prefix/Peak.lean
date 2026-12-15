import CCV.Prefix.History
import CCV.Variance.Main
import CCV.Capacity.Readout

namespace CCV.Prefix

variable {M k n m a : Nat} {xs past : List Nat}

theorem Trace.cube_bound (tr : Trace M k xs past) (count : k ≤ n) (scale : 4096*n^3 ≤ M)
    (ha : a ∈ xs ++ past) : a^3 ≤ (240*M)^3*n := by
  obtain ⟨H, run, live, saved⟩ := tr.budget count scale
  have le : a ≤ H 1 := by
    rcases List.mem_append.mp ha with h | h
    · exact Nat.le_trans (le_top_one h) (live 1)
    · exact saved a h
  exact Nat.le_trans (Nat.pow_le_pow_left le 3) (run.cube_bound (Nat.le_refl _) (Nat.le_refl _))

theorem Trace.height_le (tr : Trace M k xs past) (count : k ≤ n) (scale : 4096*n^3 ≤ M)
    (hnm : n ≤ m^3) (ha : a ∈ xs ++ past) : a ≤ 240*M*m := by
  obtain ⟨H, run, live, saved⟩ := tr.budget count scale
  apply Nat.le_trans _ (run.height_le hnm (Nat.le_refl _) (Nat.le_refl _))
  rcases List.mem_append.mp ha with h | h
  · exact Nat.le_trans (le_top_one h) (live 1)
  · exact saved a h

/-- Read a certified historical slot. The zero-operation value bound is
`Capacity.readout_zero`; capacity with M = 0 is not a source certificate. -/
theorem Trace.readout (tr : Trace M k xs past) (count : k ≤ n) (hM : M = 4096*n^3)
    (hm : 0 < m) (hn : 0 < n) (hnm : n ≤ m^3) (ha : a ∈ xs ++ past)
    {x : Rat} (hx : x ≤ Capacity.cap M a) : (2 : Rat)^18 * x < (9/8 : Rat)^(4096*m) := by
  have h := Capacity.readout hm hn hnm hM (tr.height_le count (Nat.le_of_eq hM.symm) hnm ha)
  exact Rat.not_le.mp fun bad => Rat.not_le.mpr h (Rat.le_trans bad
    (Rat.mul_le_mul_of_nonneg_left hx (Rat.pow_nonneg (by decide))))

#print axioms Trace.cube_bound
#print axioms Trace.height_le
#print axioms Trace.readout

end CCV.Prefix
