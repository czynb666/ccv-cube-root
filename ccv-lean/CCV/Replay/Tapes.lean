import CCV.Replay.Eval

namespace CCV.Replay

/-- A stack of height `h` uses cells `0` through `h`, with the head on `h`.
    Cell zero is a permanent bottom marker. A pop clears the cell it leaves.
    A push moves right and writes the new top. -/
inductive Tape where
  | root | main | aux | past | todo

variable {g : Gen} {p x : List Bool} {s t : State g} {n : Nat}

def Tape.height (u : Tape) (s : State g) : Nat :=
  match u with
  | .root => s.root.length
  | .main => s.a.length
  | .aux => s.b.length
  | .past => s.past.length
  | .todo => s.todo.length

def Tape.payload : Tape → Nat
  | .root | .main | .aux => 1
  | .past | .todo => 4

inductive Cell (α : Type) where
  | blank | bottom | data (v : α)

/-- One extra bit distinguishes payload from the two reserved symbols. -/
def Cell.encode {α β : Type} (lo hi : β) (f : α → β) : Cell α → Bool × β
  | .blank => (false, lo)
  | .bottom => (false, hi)
  | .data a => (true, f a)

theorem Cell.encode_inj {α β : Type} {lo hi : β} {f : α → β}
    (h : lo ≠ hi) (hf : ∀ {a b}, f a = f b → a = b) {c c' : Cell α}
    (he : c.encode lo hi f = c'.encode lo hi f) : c = c' := by
  cases c <;> cases c' <;> simp [Cell.encode, h, Ne.symm h] at he ⊢
  exact hf he

def bitCell := Cell.encode false true (id : Bool → Bool)

def frameCell := Cell.encode ((false, false), false, false) ((true, true), true, true) Frame.bits

theorem bitCell_inj {a b : Cell Bool} (h : bitCell a = bitCell b) : a = b :=
  Cell.encode_inj (by decide : false ≠ true) (f := id) (fun he => he) h

theorem frameCell_inj {a b : Cell Frame} (h : frameCell a = frameCell b) : a = b :=
  Cell.encode_inj (lo := ((false, false), false, false)) (hi := ((true, true), true, true))
    (by decide) Frame.bits_inj h

theorem Edit.locality {α : Type} (e : Edit α) (a : List α) :
    (e.act a).length ≤ a.length + 1 ∧ a.length ≤ (e.act a).length + 1 ∧
    (e.act a).reverse.take (a.length - 1) = a.reverse.take (a.length - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · cases e <;> cases a <;> simp [Edit.act] <;> omega
  · cases e <;> cases a <;> simp [Edit.act] <;> omega
  · cases e with
    | keep => rfl
    | pop | replace => cases a <;> simp [Edit.act] <;> exact List.take_of_length_le (by simp)
    | push => rw [act, List.reverse_cons, List.take_append_of_le_length] <;> simp

theorem step_head (h : step p x s = some t) (u : Tape) :
    u.height t ≤ u.height s + 1 ∧ u.height s ≤ u.height t + 1 := by
  obtain ⟨i, _, rfl⟩ := Option.map_eq_some_iff.mp h
  cases u
  · exact ⟨(i.root.locality _).1, (i.root.locality _).2.1⟩
  · exact ⟨(i.a.locality _).1, (i.a.locality _).2.1⟩
  · exact ⟨(i.b.locality _).1, (i.b.locality _).2.1⟩
  · exact ⟨(i.past.locality _).1, (i.past.locality _).2.1⟩
  · exact ⟨(i.todo.locality _).1, (i.todo.locality _).2.1⟩

theorem Tape.charged (u : Tape) (s : State g) : u.payload * u.height s ≤ cost s := by
  cases u <;> simp only [payload, height, cost] <;> omega

/-- A cell is charged even after the head withdraws and the cell is cleared.
    Include all cells preloaded with the root in the initial configuration. -/
def Tape.used (u : Tape) (p x : List Bool) (s : State g) (n k : Nat) : Prop :=
  ∃ i, i ≤ n ∧ ∃ a, Run.iter (step p x) s i = some a ∧ k ≤ u.height a

theorem Tape.used_iff (u : Tape) (k : Nat) :
    u.used p x s n k ↔ k ≤ Run.peak (step p x) u.height s n := by
  constructor
  · rintro ⟨i, hi, a, ha, hk⟩
    exact Nat.le_trans hk (Run.le_peak hi ha)
  · intro hk
    obtain ⟨i, hi, a, ha, he⟩ := Run.peak_attained (step p x) u.height s n
    exact ⟨i, hi, a, ha, he.symm ▸ hk⟩

def Tape.bits (u : Tape) (p x : List Bool) (s : State g) (n : Nat) : Nat :=
  (u.payload + 1) * (Run.peak (step p x) u.height s n + 1)

/-- Sum of separate historical maxima on the five tapes, not just the
    largest simultaneous occupancy. Each cell includes a marker bit. -/
def workBits (p x : List Bool) (s : State g) (n : Nat) : Nat :=
  Tape.root.bits p x s n + Tape.main.bits p x s n + Tape.aux.bits p x s n +
    Tape.past.bits p x s n + Tape.todo.bits p x s n

theorem Tape.peak_charged (u : Tape) (p x : List Bool) (s : State g) (n : Nat) :
    u.payload * Run.peak (step p x) u.height s n ≤ Run.peak (step p x) cost s n := by
  obtain ⟨i, hi, a, ha, he⟩ := Run.peak_attained (step p x) u.height s n
  rw [← he]
  exact Nat.le_trans (u.charged a) (Run.le_peak hi ha)

theorem workBits_le (p x : List Bool) (s : State g) (n : Nat) :
    workBits p x s n ≤ 9 * Run.peak (step p x) cost s n + 16 := by
  have hr := Tape.root.peak_charged p x s n
  have ha := Tape.main.peak_charged p x s n
  have hb := Tape.aux.peak_charged p x s n
  have hl := Tape.past.peak_charged p x s n
  have ht := Tape.todo.peak_charged p x s n
  simp only [workBits, Tape.bits, Tape.payload] at *
  omega

theorem Implements.tapes {d : Dag} {w space i : Nat} (h : Implements g p d w space)
    (x : List Bool) (hi : i < d.size) :
    ∃ n, Run.iter (step p x) (initial g (word w i)) n = some (final g (word w i) (d.eval x i)) ∧
      workBits p x (initial g (word w i)) n ≤ 9 * (w + space + 4 * d.depth i) + 16 := by
  obtain ⟨n, hn, hb⟩ := h.execute x hi
  exact ⟨n, hn, Nat.le_trans (workBits_le _ _ _ _) (by omega)⟩

#print axioms bitCell_inj
#print axioms frameCell_inj
#print axioms Edit.locality
#print axioms step_head
#print axioms Tape.used_iff
#print axioms Implements.tapes

end CCV.Replay
