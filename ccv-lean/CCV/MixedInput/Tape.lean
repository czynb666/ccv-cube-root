import CCV.MixedInput.Bridge

namespace CCV.MixedInput
open Model Sharing Encoding.Extra.Mixed

variable {m n N : Nat}

abbrev Answer (N : Nat) := Nat → Option (Val N)

/-- Totalize the numerical consumer over every atom dimension. -/
def answers : (N : Nat) → Data m n N → Option (Answer N)
  | 0, _ => none
  | a+1, b => if hn : 3 ≤ a+1 then interpret hn b else none

theorem answers_eq (b : Data m n N) : answers N b = (execute b).map Store.out := by
  by_cases hn : 3 ≤ N
  · cases N with
    | zero => omega
    | succ a => rw [answers, dite_eq_left hn, interpret_eq]
  · have bad := execute_none_iff.mpr ((reject_iff (b := b)).mpr (.inl (by omega)))
    rw [bad, Option.map_none]
    cases N with
    | zero => rfl
    | succ a => rw [answers, dite_eq_right hn]

/-- Wrong lengths are rejected at the list boundary. The fixed-arity DAG
    itself receives exactly `inputs m n N` wires. -/
def evaluate (m n N : Nat) (xs : List Bool) : Option (Answer N) :=
  (Encoding.Extra.Tape.fromList m (size m n N) ((N+5)*n) xs).bind (answers N)

def assignment (m : Nat) (xs : List Bool) (i : Nat) := if i < m then inputEnv xs i else false

theorem evaluate_eq (m n N : Nat) (xs : List Bool) :
    evaluate m n N xs = (parseBits m n N xs).bind fun ds =>
      (run (assignment m xs) (List.ofFn ds)).map Store.out := by
  rw [evaluate, parseBits]
  cases h : Encoding.Extra.Tape.fromList m (size m n N) ((N+5)*n) xs with
  | none => rfl
  | some b =>
    have ha : assignment m xs = b.input := by
      funext i
      rw [assignment, Encoding.Extra.Tape.fromList_iff.mp h, input_eq]
      rfl
    rw [Option.bind_some, Option.bind_some, answers_eq, ha, execute]
    cases decode b <;> rfl

theorem evaluate_iff (m n N : Nat) (xs : List Bool) (y : Answer N) :
    evaluate m n N xs = some y ↔ ∃ b : Data m n N, ∃ ds s,
      xs = List.ofFn b.bits ∧ Reads b ds ∧ 3 ≤ N ∧ run b.input (List.ofFn ds) = some s ∧ s.out = y := by
  rw [evaluate, Option.bind_eq_some_iff]
  simp only [Encoding.Extra.Tape.fromList_iff, answers_eq, Option.map_eq_some_iff, execute_iff]
  constructor
  · rintro ⟨b, he, s, ⟨d, hr, hn, hv⟩, ho⟩
    exact ⟨b, d, s, he, hr, hn, hv, ho⟩
  · rintro ⟨b, d, s, he, hr, hn, hv, ho⟩
    exact ⟨b, he, s, ⟨d, hr, hn, hv⟩, ho⟩

theorem evaluate_flag (m n N : Nat) (xs : List Bool) :
    (evaluate m n N xs).isSome = true ↔
      xs.length = inputs m n N ∧ (circuit m n N).eval xs (flag m n N) = true := by
  rw [flag_bits, evaluate]
  simp only [parseBits, ← Option.isSome_iff_exists]
  cases Encoding.Extra.Tape.fromList m (size m n N) ((N+5)*n) xs with
  | none => rfl
  | some b =>
    rw [Option.bind_some, Option.bind_some, answers_eq, Option.isSome_map]
    simp only [← Option.ne_none_iff_isSome, ne_eq, execute_none_iff]

#print axioms answers_eq
#print axioms evaluate_eq
#print axioms evaluate_iff
#print axioms evaluate_flag

end CCV.MixedInput
