import CCV.Replay.Tapes

namespace CCV.Replay

variable {g : Gen} {p x : List Bool} {s t : State g} {n : Nat}

def PC.all (g : Gen) : List (PC g) :=
  [.flip, .spill, .copy, .query, .borrow, .restore, .clear false, .clear true,
   .back false, .back true, .reply (.lit false), .reply (.lit true), .reply .inp,
   .reply (.bin .and), .reply (.bin .or), .reply (.bin .xor), .reply (.bin .nand)] ++
  (List.finRange g.states).map (.generate none ·) ++
  (List.finRange g.states).map (.generate (some false) ·) ++
  (List.finRange g.states).map (.generate (some true) ·)

theorem PC.count (g : Gen) : (PC.all g).length = 17 + 3 * g.states := by
  simp [all]; omega

theorem PC.mem_all (c : PC g) : c ∈ PC.all g := by
  cases c with
  | generate q k =>
    cases q with
    | none => simp [all, List.mem_finRange]
    | some b => cases b <;> simp [all, List.mem_finRange]
  | reply t =>
    cases t with
    | lit b => cases b <;> simp [all]
    | bin op => cases op <;> simp [all]
    | inp => simp [all]
  | clear b | back b => cases b <;> simp [all]
  | _ => simp [all]

def Frame.all : List Frame :=
  [.left .and, .left .or, .left .xor, .left .nand,
   .right .and false, .right .and true, .right .or false, .right .or true,
   .right .xor false, .right .xor true, .right .nand false, .right .nand true]

theorem Frame.mem_all (f : Frame) : f ∈ Frame.all := by
  cases f with
  | left op => cases op <;> decide
  | right op b => cases op <;> cases b <;> decide

namespace Cover

def suffixes : List Bool → List (List Bool)
  | [] => [[]]
  | v :: vs => (v :: vs) :: suffixes vs

theorem mem_suffixes (xs : List Bool) : xs ∈ suffixes xs := by
  cases xs <;> simp [suffixes]

theorem tail_mem {xs ys : List Bool} (h : ys ∈ suffixes xs) : ys.tail ∈ suffixes xs := by
  induction xs with
  | nil => simp [suffixes] at h; subst ys; exact mem_suffixes []
  | cons v xs ih =>
    rw [suffixes, List.mem_cons] at h ⊢
    cases h with
    | inl he => subst ys; exact .inr (mem_suffixes xs)
    | inr hh => exact .inr (ih hh)

def cursors (p x : List Bool) := [] :: (suffixes p ++ suffixes x)

theorem cursor_count (p x : List Bool) : (cursors p x).length = p.length + x.length + 3 := by
  have len (a : List Bool) : (suffixes a).length = a.length + 1 := by
    induction a <;> simp_all [suffixes]
  simp [cursors, len]; omega

theorem read_cursor (m : Read) {r : List Bool} (hr : r ∈ cursors p x) :
    m.act p x r ∈ cursors p x := by
  cases m with
  | hold => exact hr
  | close => exact .head _
  | data => exact .tail _ (List.mem_append_right _ (mem_suffixes x))
  | params => exact .tail _ (List.mem_append_left _ (mem_suffixes p))
  | next =>
    simp only [cursors, List.mem_cons, List.mem_append] at hr ⊢
    rcases hr with (rfl | h | h)
    · exact .inl rfl
    · exact .inr (.inl (tail_mem h))
    · exact .inr (.inr (tail_mem h))

theorem cursor_step (hs : s.rest ∈ cursors p x) (h : step p x s = some t) :
    t.rest ∈ cursors p x := by
  obtain ⟨i, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact read_cursor i.read hs

theorem cursor_iter (hs : s.rest ∈ cursors p x) (h : Run.iter (step p x) s n = some t) :
    t.rest ∈ cursors p x := by
  induction n generalizing s with
  | zero => cases Option.some.inj h; exact hs
  | succ n ih =>
    cases he : step p x s with
    | none => simp [Run.iter, he] at h
    | some a => exact ih (cursor_step hs he) (by simpa [Run.iter, he] using h)

/-- A proof-only cover of all stacks of height at most `b`. -/
def stacks {α : Type} (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | b + 1 => [] :: alphabet.flatMap fun v => (stacks alphabet b).map (v :: ·)

theorem mem_stacks {α : Type} {a : List α} (full : ∀ v, v ∈ a)
    {xs : List α} {b : Nat} (h : xs.length ≤ b) : xs ∈ stacks a b := by
  induction b generalizing xs with
  | zero => cases xs <;> simp_all [stacks]
  | succ b ih =>
    cases xs with
    | nil => exact .head _
    | cons v xs =>
      exact .tail _ (List.mem_flatMap.mpr ⟨v, full v,
        List.mem_map.mpr ⟨xs, ih (Nat.le_of_succ_le_succ h), rfl⟩⟩)

def states (g : Gen) (p x : List Bool) (b : Nat) : List (State g) :=
  let binary := stacks [false, true] b
  let frames := stacks Frame.all (b / 4)
  (PC.all g).flatMap fun pc => binary.flatMap fun r => binary.flatMap fun a =>
    binary.flatMap fun z => frames.flatMap fun past => frames.flatMap fun todo =>
      (cursors p x).map fun rest => ⟨pc, r, a, z, past, todo, rest⟩

theorem mem_states {b : Nat} (hc : cost s ≤ b) (hr : s.rest ∈ cursors p x) :
    s ∈ states g p x b := by
  have full (v : Bool) : v ∈ [false, true] := by cases v <;> decide
  unfold cost at hc
  simp only [states, List.mem_flatMap, List.mem_map]
  exact ⟨s.pc, s.pc.mem_all, s.root, mem_stacks full (by omega), s.a, mem_stacks full (by omega),
    s.b, mem_stacks full (by omega), s.past, mem_stacks Frame.mem_all (by omega), s.todo,
    mem_stacks Frame.mem_all (by omega), s.rest, hr, rfl⟩

end Cover

/-- The controller and head positions cannot hide unbounded information.
    This cover is not built, nor is its cardinality stored, by the machine. -/
theorem Implements.finite_run {d : Dag} {w space i : Nat} (h : Implements g p d w space)
    (x : List Bool) (hi : i < d.size) :
    let b := liveBound (d.depth i) space w
    ∃ n, n < (Cover.states g p x b).length ∧
      Run.iter (step p x) (initial g (word w i)) n = some (final g (word w i) (d.eval x i)) ∧
      Run.peak (step p x) cost (initial g (word w i)) n ≤ b := by
  intro b
  obtain ⟨n, hn, hb⟩ := h.execute x hi
  refine ⟨n, Run.terminal_lt_length hn (final_step _ _ _ _) _ ?_, hn, hb⟩
  intro k a ha
  exact Cover.mem_states (h.reachable_cost hi ha) (Cover.cursor_iter (.head _) ha)

#print axioms PC.count
#print axioms PC.mem_all
#print axioms Cover.cursor_iter
#print axioms Implements.finite_run

end CCV.Replay
