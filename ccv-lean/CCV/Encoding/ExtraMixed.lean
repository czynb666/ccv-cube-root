import CCV.Encoding.ExtraRow
import CCV.Model.Checking
import CCV.Model.Semantics

namespace CCV.Encoding.Extra.Mixed

open Model

variable {m n N : Nat}

abbrev Data (m n N : Nat) := Tape m (size m n N) ((N+5) * n)
abbrev Rows (n N : Nat) := Fin n → Gate N

def record (b : Data m n N) (i : Fin n) : Record N :=
  Record.read N (fun j => b.field (j + (N+5) * i.val))

def Complete (b : Data m n N) : Prop := ∀ i, ((record b i).decode m).isSome = true

instance (b : Data m n N) : Decidable (Complete b) := by unfold Complete; infer_instance

def Reads (b : Data m n N) (d : Rows n N) : Prop :=
  ∀ i, record b i = code (d i) ∧ InputOK m (d i)

def build (b : Data m n N) (h : Complete b) : Rows n N :=
  fun i => ((record b i).decode m).get (h i)

theorem reads_build (b : Data m n N) (h : Complete b) : Reads b (build b h) :=
  fun i => Record.decode_iff.mp (Option.some_get (h i)).symm

variable {b : Data m n N} {d e : Rows n N}

theorem Reads.complete (h : Reads b d) : Complete b := fun i =>
  Option.isSome_iff_exists.mpr ⟨d i, Record.decode_iff.mpr (h i)⟩

theorem Reads.unique (h : Reads b d) (g : Reads b e) : d = e := by
  funext i
  exact Option.some.inj ((Record.decode_iff.mpr (h i)).symm.trans (Record.decode_iff.mpr (g i)))

theorem incomplete_iff : ¬ Complete b ↔ ∃ i, ¬ ∃ g, record b i = code g ∧ InputOK m g := by
  simp only [← Record.reject_iff]
  constructor
  · intro h
    apply Decidable.byContradiction
    intro hn
    apply h
    intro i
    cases he : (record b i).decode m with
    | none => exact False.elim (hn ⟨i, he⟩)
    | some g => rfl
  · rintro ⟨i, he⟩ h
    have hi := h i
    rw [he] at hi
    contradiction

/-- Static validity depends only on the rows, not on an input assignment. -/
def decode (b : Data m n N) : Option (Rows n N) :=
  if h : Complete b then
    let d := build b h
    if 3 ≤ N ∧ WellTyped (List.ofFn d) then some d else none
  else none

theorem decode_iff : decode b = some d ↔ Reads b d ∧ 3 ≤ N ∧ WellTyped (List.ofFn d) := by
  constructor
  · rw [decode]
    split
    next h =>
      dsimp only
      split
      next g =>
        intro he
        obtain rfl := Option.some.inj he
        exact ⟨reads_build b h, g⟩
      next => simp
    next => simp
  · rintro ⟨h, hg⟩
    rw [decode, dite_eq_left h.complete, (reads_build b h.complete).unique h]
    exact ite_eq_left hg

/-- A first bad row is located relative to a well-typed prefix, not an arbitrary store. -/
def Fault (d : Rows n N) : Prop :=
  ∃ pre g post, List.ofFn d = pre ++ g :: post ∧ WellTyped pre ∧ BadAt (kindsOf pre) g

theorem fault_iff : Fault d ↔ ¬ WellTyped (List.ofFn d) := by
  rw [Fault, ← check_none_iff_badAt, wellTyped_iff_check]
  cases check (List.ofFn d) <;> simp

theorem reject_iff : decode b = none ↔ N < 3 ∨
    (∃ i, ¬ ∃ g, record b i = code g ∧ InputOK m g) ∨ ∃ d, Reads b d ∧ Fault d := by
  rw [← incomplete_iff]
  constructor
  · intro he
    by_cases hN : 3 ≤ N
    · by_cases hr : Complete b
      · refine .inr (.inr ⟨build b hr, reads_build b hr, fault_iff.mpr ?_⟩)
        intro hw
        have h := decode_iff.mpr ⟨reads_build b hr, hN, hw⟩
        rw [he] at h
        contradiction
      · exact .inr (.inl hr)
    · exact .inl (by omega)
  · intro bad
    cases he : decode b with
    | none => rfl
    | some d =>
      obtain ⟨hr, hN, hw⟩ := decode_iff.mp he
      rcases bad with h | h | ⟨e, g, hf⟩
      · omega
      · exact False.elim (h hr.complete)
      · obtain rfl := hr.unique g
        exact False.elim (fault_iff.mp hf hw)

def execute (b : Data m n N) : Option (Store (Val N)) :=
  (decode b).bind fun d => run b.input (List.ofFn d)

theorem execute_iff {a : Store (Val N)} : execute b = some a ↔
    ∃ d, Reads b d ∧ 3 ≤ N ∧ run b.input (List.ofFn d) = some a := by
  rw [execute, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨d, hd, h⟩
    obtain ⟨hr, hN, _⟩ := decode_iff.mp hd
    exact ⟨d, hr, hN, h⟩
  · rintro ⟨d, hr, hN, h⟩
    exact ⟨d, decode_iff.mpr ⟨hr, hN, (wellTyped_iff_run b.input _).mpr ⟨a, h⟩⟩, h⟩

theorem execute_none_iff : execute b = none ↔ decode b = none := by
  cases hd : decode b with
  | none => simp [execute, hd]
  | some d =>
    obtain ⟨a, ha⟩ := (wellTyped_iff_run b.input _).mp (decode_iff.mp hd).2.2
    simp [execute, hd, ha]

theorem execute_linear {a : Store (Val N)} (h : execute b = some a) :
    a.time = n ∧ a.used.Nodup ∧ ∀ p v, a.out p = some v → p < 2*n := by
  obtain ⟨d, _, _, hr⟩ := execute_iff.mp h
  obtain ⟨ht, _, _, hv⟩ := run_linear hr
  rw [List.length_ofFn] at ht
  exact ⟨ht, hv.linear, fun p v hp => ht ▸ hv.bound p v hp⟩

#print axioms decode_iff
#print axioms reject_iff
#print axioms execute_iff
#print axioms execute_none_iff
#print axioms execute_linear

end CCV.Encoding.Extra.Mixed
