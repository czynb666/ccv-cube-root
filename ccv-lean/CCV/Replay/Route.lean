import CCV.Replay.Lift

namespace CCV.Replay

variable {g : Gen} {p x : List Bool} {budget : Nat}

private theorem flip_run (root : List Bool) (past todo : List Frame)
    (hb : root.length + 4 * (past.length + todo.length) ≤ budget) :
    Segment (g := g) p x budget ⟨.flip, root, [], [], past, todo, []⟩
      ⟨.spill, root, [], [], [], past.reverse ++ todo, []⟩ := by
  induction past generalizing todo with
  | nil => exact .single rfl hb hb
  | cons f past ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact .cons rfl hb (ih (f :: todo) (by simp only [List.length_cons] at *; omega))

private theorem spill_run (root b : List Bool) (todo : List Frame)
    (hb : root.length + b.length + 4 * todo.length ≤ budget) :
    Segment (g := g) p x budget ⟨.spill, root, [], b, [], todo, []⟩
      ⟨.copy, [], [], root.reverse ++ b, [], todo, []⟩ := by
  induction root generalizing b with
  | nil => exact .single rfl (by simpa [cost] using hb) (by simpa [cost] using hb)
  | cons v root ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact .cons rfl (by simpa [cost] using hb)
      (ih (v :: b) (by simp only [List.length_cons] at *; omega))

private theorem copy_run (root a b : List Bool) (todo : List Frame)
    (hb : root.length + a.length + 2 * b.length + 4 * todo.length ≤ budget) :
    Segment (g := g) p x budget ⟨.copy, root, a, b, [], todo, []⟩
      (query (b.reverse ++ root) [] todo (b.reverse ++ a)) := by
  induction b generalizing root a with
  | nil => exact .single rfl (by simpa [cost] using hb) (by simpa [query, cost] using hb)
  | cons v b ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact .cons rfl (by simp [cost]; simp only [List.length_cons] at hb; omega)
      (ih (v :: root) (v :: a) (by simp only [List.length_cons] at *; omega))

/-- Physically reverse the frames, then spill and reproduce the root one
    bit at a time. No built-in `reverse` or address copy occurs in `step`. -/
theorem restart (root : List Bool) (path : List Frame)
    (hb : 2 * root.length + 4 * path.length ≤ budget) :
    Segment (g := g) p x budget (enter root path) (query root [] path.reverse root) := by
  have r₁ := flip_run (g := g) (p := p) (x := x) (budget := budget) root path [] (by simp; omega)
  have r₂ := spill_run (g := g) (p := p) (x := x) (budget := budget) root [] path.reverse
    (by simp; omega)
  have r₃ := copy_run (g := g) (p := p) (x := x) (budget := budget) [] [] root.reverse path.reverse
    (by simpa using hb)
  simp only [List.append_nil, List.reverse_reverse] at r₁ r₂ r₃
  exact r₁.trans (r₂.trans r₃)

variable {d : Dag} {w space i j : Nat}

/-- A split path during replay. `past` is restored in stack order; `todo`
    is consumed root first. A nonempty `todo` asks for a single child, and
    the empty tail asks for the actual target's record. -/
theorem traverse (root : List Bool) (past todo : List Frame)
    (hg : g.Realizes p d w space) (hd : d.Descent i (todo.map Frame.dir) j)
    (hb : root.length + space + 4 * (past.length + todo.length) ≤ budget) :
    Segment (g := g) p x budget (query root past todo (word w i))
      (reply root (todo.reverse ++ past) [] (d.gate j).tag ((d.gate j).out w none)) := by
  induction todo generalizing i past with
  | nil =>
    cases hd with
    | nil hi => exact generate root past [] hg hi hb
  | cons f todo ih =>
    rw [List.map_cons] at hd
    cases hd with
    | @cons _ _ l r op _ _ hi he ht =>
      have call := generate (x := x) root past (f :: todo) hg hi hb
      rw [he] at call
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      have tail := ih (f :: past) ht (by simp only [List.length_cons] at hb ⊢; omega)
      exact call.trans (.cons rfl call.end_le tail)

def AtGate (d : Dag) (root : Nat) (path : List Frame) (i : Nat) : Prop :=
  d.Descent root (path.reverse.map Frame.dir) i

theorem AtGate.extend {root l r : Nat} {path : List Frame} {op : Op}
    (ha : AtGate d root path i) (f : Frame) (he : d.gate i = .bin op l r) :
    AtGate d root (f :: path) (if f.dir then r else l) := by
  unfold AtGate at *
  simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] using ha.snoc f.dir he

theorem AtGate.bound {root : Nat} {path : List Frame} (ha : AtGate d root path i) :
    path.length + d.depth i ≤ d.depth root := by
  unfold AtGate at ha
  simpa using ha.depth_bound

/-- Recover the address and request the gate, with no work left behind
    other than the original path, root and the specified query output. -/
theorem replay {root : Nat} {path : List Frame} (hg : g.Realizes p d w space)
    (ha : AtGate d root path i) (hb : w + space + 4 * path.length ≤ budget) :
    Segment (g := g) p x budget (enter (word w root) path)
      (reply (word w root) path [] (d.gate i).tag ((d.gate i).out w none)) := by
  unfold AtGate at ha
  have hw := hg.width_le (Nat.zero_lt_of_lt ha.target)
  have rt := traverse (x := x) (budget := budget) (word w root) [] path.reverse hg ha (by simpa using hb)
  rw [List.reverse_reverse, List.append_nil] at rt
  exact (restart _ _ (by rw [length_word]; omega)).trans rt

#print axioms restart
#print axioms traverse
#print axioms replay

end CCV.Replay
