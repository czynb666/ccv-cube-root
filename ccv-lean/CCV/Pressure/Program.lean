import CCV.Pressure.Grid

namespace CCV.Pressure

variable {K : Type} {g : Ops K} {v : Nat → K} {R : K}

theorem tree_root (g : Ops K) (n i : Nat) (hv : ∀ j, i ≤ j → j < i + 2^n → v j = R) :
    run g v (tree i n) i = treeValue g R n := by
  induction n generalizing v i with
  | zero => exact hv i (Nat.le_refl _) (by simp)
  | succ n ih =>
    rw [Nat.pow_succ] at hv
    let left := run g v (tree i n)
    have hl : left i = treeValue g R n := ih i (fun j hj h => hv j hj (by omega))
    have hp : 0 < 2^n := Nat.pow_pos (by decide)
    have hr : run g left (tree (i + 2^n) n) (i + 2^n) = treeValue g R n := by
      apply ih
      intro j hj h
      unfold left
      rw [run_idle]
      · exact hv j (by omega) (by omega)
      · intro p hm
        have := tree_mem hm
        omega
    have keep : run g left (tree (i + 2^n) n) i = left i := by
      apply run_idle
      intro p hm
      have := tree_mem hm
      omega
    rw [tree, run_snoc, run_append, treeValue]
    simp only [step, ite_true]
    congr 1
    exact keep.trans hl

theorem program_eval (g : Ops K) (R : K) (d : Nat) :
    run g (fun _ => R) (program d) (output d) =
      g.meet (run g (fun _ => R) (phases d) (output d)) (treeValue g R 4) := by
  rw [program, run_snoc, run_append]
  simp only [step, ite_true]
  congr 1
  · apply run_idle
    intro p hm
    have := tree_mem hm
    have := output_lt d
    omega
  · apply tree_root
    intro j hj _
    apply run_idle
    intro p hp
    have := phases_legal d p hp
    unfold treeStart at hj
    omega

open Lean.Grind

variable [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem tree_valid (tr : Transport R g) (h : Valid R R) (n : Nat) :
    Valid R (treeValue g R n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact tr.meet ih ih

theorem program_failure (tr : Transport R g) {d : Nat} (hd : 0 < d)
    (hr : 1 < R) (cap : R ≤ 2^(d-1)) (small : R ≤ 12 → treeValue g R 4 < 1) :
    Valid R (run g (fun _ => R) (program d) (output d)) ∧
    run g (fun _ => R) (program d) (output d) < 1 := by
  have h0 : Valid R R := ⟨by grind,by grind⟩
  refine ⟨tr.valid_run (fun _ => h0) _ _, ?_⟩
  rw [program_eval]
  apply tr.finish (tr.valid_run (fun _ => h0) _ _) (tree_valid tr h0 _)
  rcases Std.IsLinearPreorder.le_total R 12 with h | h
  · exact .inr (small h)
  · exact .inl (phases_lt_one tr hd h cap)

#print axioms tree_root
#print axioms program_eval
#print axioms program_failure

end CCV.Pressure
