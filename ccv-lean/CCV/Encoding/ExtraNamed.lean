import CCV.Encoding.ExtraBits
import CCV.Model.Named
import CCV.Words.ProductsTree

namespace CCV.Encoding.Extra.Named

open Words

variable {m w n : Nat}

/-- All source indices may coincide. Even a time-zero query must name a wire. -/
structure Task (m w n : Nat) where
  src : Fin w → Fin m
  pair : Fin n → Fin w × Fin w
  time : Fin (n + 1)
  wire : Fin w

def Task.source (d : Task m w n) (i : Fin w) : Nat := (d.src i).val
def Task.steps (d : Task m w n) := List.ofFn d.pair
def Task.gates (d : Task m w n) := Model.Named.compile d.source d.steps
def Task.loc (d : Task m w n) (t : Nat) (i : Fin w) := Model.Named.port (d.steps.take t) i
def Task.state (d : Task m w n) (x : Nat → Bool) (t : Nat) :=
  Model.Named.run (fun j => x (d.source j)) (d.steps.take t)

@[simp] theorem Task.steps_length (d : Task m w n) : d.steps.length = n := by simp [Task.steps]

def size (m w n : Nat) := width (m + w + n)

/-- Assignment, query time and wire, source labels, then two columns of endpoints. -/
abbrev Data (m w n : Nat) := Tape m (size m w n) (2 + w + n + n)

def left (w j : Nat) := 2 + w + j
def right (w n j : Nat) := 2 + w + n + j

def Ranges (b : Data m w n) : Prop :=
  b.field 0 < n + 1 ∧ b.field 1 < w ∧ (∀ i : Fin w, b.field (2 + i.val) < m) ∧
    ∀ j : Fin n, b.field (left w j.val) < w ∧ b.field (right w n j.val) < w

instance (b : Data m w n) : Decidable (Ranges b) := by unfold Ranges; infer_instance

def Reads (b : Data m w n) (d : Task m w n) : Prop :=
  b.field 0 = d.time.val ∧ b.field 1 = d.wire.val ∧
    (∀ i, b.field (2 + i.val) = (d.src i).val) ∧
    ∀ j, b.field (left w j.val) = (d.pair j).1.val ∧
      b.field (right w n j.val) = (d.pair j).2.val

def build (b : Data m w n) (h : Ranges b) : Task m w n where
  src i := ⟨_, h.2.2.1 i⟩
  pair j := (⟨_, (h.2.2.2 j).1⟩, ⟨_, (h.2.2.2 j).2⟩)
  time := ⟨_, h.1⟩
  wire := ⟨_, h.2.1⟩

theorem reads_build (b : Data m w n) (h : Ranges b) : Reads b (build b h) :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

variable {b : Data m w n} {d e : Task m w n} {s : Nat}

theorem Reads.ranges (h : Reads b d) : Ranges b := by
  refine ⟨by rw [h.1]; exact d.time.isLt, by rw [h.2.1]; exact d.wire.isLt, ?_, ?_⟩
  · intro i
    rw [h.2.2.1]
    exact (d.src i).isLt
  · intro j
    rw [(h.2.2.2 j).1, (h.2.2.2 j).2]
    exact ⟨(d.pair j).1.isLt, (d.pair j).2.isLt⟩

theorem Reads.unique (h : Reads b d) (g : Reads b e) : d = e := by
  have src : d.src = e.src := funext fun i => Fin.ext ((h.2.2.1 i).symm.trans (g.2.2.1 i))
  have pair : d.pair = e.pair := funext fun i => Prod.ext
    (Fin.ext ((h.2.2.2 i).1.symm.trans (g.2.2.2 i).1))
    (Fin.ext ((h.2.2.2 i).2.symm.trans (g.2.2.2 i).2))
  have time : d.time = e.time := Fin.ext (h.1.symm.trans g.1)
  have wire : d.wire = e.wire := Fin.ext (h.2.1.symm.trans g.2.1)
  cases d; cases e
  simp only [Task.mk.injEq] at *
  exact ⟨src, pair, time, wire⟩

/-- Charge is computed directly on untyped endpoint fields. -/
def charge (b : Data m w n) (t : Nat) : Nat :=
  natSum t (fun j => (b.field (left w j) != b.field (right w n j)).toNat)

theorem Task.take_succ (d : Task m w n) {j : Nat} (hj : j < n) :
    d.steps.take (j+1) = d.steps.take j ++ [d.pair ⟨j, hj⟩] := by
  rw [List.take_succ_eq_append_getElem (by simpa using hj)]
  simp [Task.steps]

theorem Reads.count_take (h : Reads b d) {t : Nat} (ht : t ≤ n) :
    charge b t = Model.Named.count (d.steps.take t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let j : Fin n := ⟨t, ht⟩
    have last := h.2.2.2 j
    rw [Task.take_succ d ht, Model.Named.count_snoc]
    change charge b t + (b.field (left w j.val) != b.field (right w n j.val)).toNat = _
    rw [last.1, last.2, ih (by omega)]
    change _ = if (d.pair j).1 = (d.pair j).2 then _ else _
    by_cases e : (d.pair j).1 = (d.pair j).2
    · simp [e]
    · have ne : (d.pair j).1.val ≠ (d.pair j).2.val := fun v => e (Fin.ext v)
      simp [e, ne]

theorem Reads.count (h : Reads b d) : charge b n = Model.Named.count d.steps := by
  rw [h.count_take (Nat.le_refl n), List.take_of_length_le (by simp)]

def decode (s : Nat) (b : Data m w n) : Option (Task m w n) :=
  if h : Ranges b then if charge b n ≤ s then some (build b h) else none else none

theorem decode_iff : decode s b = some d ↔ Reads b d ∧ Model.Named.count d.steps ≤ s := by
  constructor
  · unfold decode
    split
    next hr =>
      split
      next hc =>
        intro he
        obtain rfl := Option.some.inj he
        exact ⟨reads_build b hr, (reads_build b hr).count ▸ hc⟩
      next => simp
    next => simp
  · rintro ⟨h, hc⟩
    rw [decode, dite_eq_left h.ranges, ite_eq_left (h.count.symm ▸ hc), (reads_build b h.ranges).unique h]

theorem reject_iff : decode s b = none ↔ ¬ Ranges b ∨ s < charge b n := by
  by_cases hr : Ranges b <;> simp [decode, hr]

#print axioms Reads.count_take
#print axioms decode_iff
#print axioms reject_iff

end CCV.Encoding.Extra.Named
