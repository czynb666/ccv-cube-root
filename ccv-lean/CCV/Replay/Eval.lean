import CCV.Replay.Route

namespace CCV.Replay

/-- The generator space already includes its main stack (query or answer).
    The additional address is the root, retained during each generator run. -/
def liveBound (depth space w : Nat) : Nat := w + space + 4 * depth

variable {g : Gen} {p x : List Bool} {d : Dag} {w space i root : Nat}
  {path : List Frame}

private theorem call_gate {t : Gate} (hg : g.Realizes p d w space)
    (ha : AtGate d root path i) (he : d.gate i = t) :
    Segment (g := g) p x (liveBound (d.depth root) space w) (enter (word w root) path)
      (reply (word w root) path [] t.tag (t.out w none)) := by
  rw [← he]
  exact replay hg ha (by have := ha.bound; unfold liveBound; omega)

private theorem ret_cost (ha : AtGate d root path i) (v : Bool) :
    cost (leave (g := g) (word w root) path v) ≤ liveBound (d.depth root) space w := by
  have := ha.bound
  simp [cost, leave, liveBound]
  omega

/-- A subcall returns to exactly its caller's frame stack. The stored left
    bits of older frames play no role in identifying the current address. -/
theorem dfs (hg : g.Realizes p d w space) (hin : d.inputs ≤ 2 ^ w)
    (ha : AtGate d root path i) :
    Segment (g := g) p x (liveBound (d.depth root) space w)
      (enter (word w root) path) (leave (word w root) path (d.eval x i)) := by
  refine d.gate_induction (P := fun j => ∀ fs, AtGate d root fs j →
    Segment (g := g) p x (liveBound (d.depth root) space w)
      (enter (word w root) fs) (leave (word w root) fs (d.eval x j)))
    (Dag.Descent.target ha) ?_ ?_ ?_ path ha
  · intro j b hj he fs hp
    have r := call_gate (x := x) hg hp he
    rw [d.eval_lit x hj he]
    exact r.trans (.single rfl r.end_le (ret_cost hp b))
  · intro j k hj he fs hp
    have r := call_gate (x := x) hg hp he
    have hk := Nat.lt_of_lt_of_le (d.inp_lt hj he) hin
    have hw := hg.width_le (Nat.zero_lt_of_lt hj)
    rw [d.eval_inp x hj he]
    exact r.trans (scan_input _ _ hk (by have := hp.bound; rw [length_word]; unfold liveBound; omega))
  · intro j op l r hj he ihl ihr fs hp
    have recd := call_gate (x := x) hg hp he
    have left := ihl _ (hp.extend (.left op) he)
    have right := ihr _ (hp.extend (.right op (d.eval x l)) he)
    rw [d.eval_bin x hj he]
    apply recd.trans
    refine .cons rfl recd.end_le (left.trans ?_)
    refine .cons rfl left.end_le (right.trans ?_)
    exact .single rfl right.end_le (ret_cost hp _)

/-- A table-independent execution contract. Both the input and the query
    index fit in the stated width. The DAG appears in the spec, not `step`. -/
structure Implements (g : Gen) (p : List Bool) (d : Dag) (w space : Nat) : Prop where
  gates : d.size ≤ 2 ^ w
  inputs : d.inputs ≤ 2 ^ w
  generator : g.Realizes p d w space

namespace Implements

theorem address (h : Implements g p d w space) (hi : i < d.size) :
    num (word w i) = i := num_word (Nat.lt_of_lt_of_le hi h.gates)

theorem run (h : Implements g p d w space) (x : List Bool) (hi : i < d.size) :
    Segment p x (liveBound (d.depth i) space w)
      (initial g (word w i)) (final g (word w i) (d.eval x i)) :=
  dfs h.generator h.inputs (root := i) (path := []) (i := i) (Dag.Descent.nil hi)

theorem execute (h : Implements g p d w space) (x : List Bool) (hi : i < d.size) :
    ∃ n, Run.iter (step p x) (initial g (word w i)) n = some (final g (word w i) (d.eval x i)) ∧
      Run.peak (step p x) cost (initial g (word w i)) n ≤ w + space + 4 * d.depth i :=
  (h.run x hi).to_iter

theorem reachable_cost (h : Implements g p d w space) (hi : i < d.size)
    {n : Nat} {s : State g} (hs : Run.iter (step p x) (initial g (word w i)) n = some s) :
    cost s ≤ liveBound (d.depth i) space w :=
  (h.run x hi).cost_le_of_terminal (final_step _ _ _ _) hs

theorem unique_halt (h : Implements g p d w space) (hi : i < d.size)
    {n : Nat} {s : State g} (hs : Run.iter (step p x) (initial g (word w i)) n = some s)
    (halt : step p x s = none) : s = final g (word w i) (d.eval x i) := by
  obtain ⟨_, ht, _⟩ := h.execute x hi
  exact (Run.iter_terminal_unique hs ht halt (final_step _ _ _ _)).2

end Implements

#print axioms dfs
#print axioms Implements.execute
#print axioms Implements.reachable_cost
#print axioms Implements.unique_halt

end CCV.Replay
