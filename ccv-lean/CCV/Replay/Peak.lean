import CCV.Replay.Eval

namespace CCV.Replay

variable {g : Gen} {p x : List Bool} {d : Dag} {w space root i j l r : Nat}
  {op : Op} {fs : List Frame} {bs : List Bool}

private theorem child_prefix (h : Implements g p d w space) (ha : AtGate d root fs i)
    (he : d.gate i = .bin op l r) (b : Bool) :
    ∃ f, AtGate d root (f :: fs) (if b then r else l) ∧
      Segment (g := g) p x (liveBound (d.depth root) space w)
        (enter (word w root) fs) (enter (word w root) (f :: fs)) := by
  have call := replay (x := x) (budget := liveBound (d.depth root) space w)
    h.generator ha (by have := ha.bound; unfold liveBound; omega)
  rw [he] at call
  have hl := ha.extend (.left op) he
  have left := dfs (x := x) h.generator h.inputs hl
  cases b with
  | false => exact ⟨_, hl, call.trans (.single rfl call.end_le left.start_le)⟩
  | true =>
    have hr := ha.extend (.right op (d.eval x l)) he
    have right := dfs (x := x) h.generator h.inputs hr
    exact ⟨_, hr, call.trans (.cons rfl call.end_le
      (left.trans (.single rfl left.end_le right.start_le)))⟩

/-- Both operands are evaluated, even when the first already determines
    the answer. Thus every dependency path is visited with the full stack. -/
theorem descent_prefix (h : Implements g p d w space) (hd : d.Descent i bs j)
    (ha : AtGate d root fs i) :
    ∃ gs, gs.length = bs.length + fs.length ∧ AtGate d root gs j ∧
      Segment (g := g) p x (liveBound (d.depth root) space w)
        (enter (word w root) fs) (enter (word w root) gs) := by
  induction hd generalizing fs with
  | nil =>
    have r := dfs (x := x) h.generator h.inputs ha
    exact ⟨fs, by simp, ha, .refl r.start_le⟩
  | cons b _ he _ ih =>
    obtain ⟨f, hf, head⟩ := child_prefix (x := x) h ha he b
    obtain ⟨gs, hlen, hg, tail⟩ := ih hf
    exact ⟨gs, by simp only [List.length_cons] at hlen ⊢; omega, hg, head.trans tail⟩

/-- Bounds for this particular evaluator, not lower bounds on other
    algorithms. At the deepest leaf it simultaneously stores two addresses
    and one frame per edge. -/
theorem Implements.peak_bounds (h : Implements g p d w space) (x : List Bool) (hi : i < d.size) :
    let s := initial g (word w i)
    ∃ n, Run.iter (step p x) s n = some (final g (word w i) (d.eval x i)) ∧
      2 * w + 4 * d.depth i ≤ Run.peak (step p x) cost s n ∧
      Run.peak (step p x) cost s n ≤ w + space + 4 * d.depth i := by
  intro s
  obtain ⟨n, hn, hb⟩ := h.execute x hi
  obtain ⟨path, j, hd, len, _⟩ := d.longest_descent hi
  obtain ⟨gs, hlen, _, part⟩ := descent_prefix (x := x) (root := i) (fs := []) h hd (Dag.Descent.nil hi)
  have hw := h.generator.width_le (Nat.zero_lt_of_lt hi)
  have prefixRun := part.trans (restart _ _ (by
    simp only [length_word, liveBound]; simp only [List.length_nil] at hlen; omega))
  obtain ⟨k, hk, _⟩ := prefixRun.to_iter
  have r := Run.of_iter hn (Nat.le_refl (Run.peak (step p x) cost s n))
  have ht := r.cost_le_of_terminal (final_step _ _ _ _) hk
  refine ⟨n, hn, ?_, hb⟩
  simp only [cost, query, length_word, List.length_reverse, List.length_nil, hlen, len] at ht
  omega

#print axioms descent_prefix
#print axioms Implements.peak_bounds

end CCV.Replay
