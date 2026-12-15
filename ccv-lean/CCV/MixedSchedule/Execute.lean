import CCV.MixedSchedule.Terminal
import CCV.MixedInput.Tape

namespace CCV.MixedSchedule

open Encoding.Extra.Mixed Model
open MixedInput (ok Answer inputs circuit flag assignment)

variable {a m P N : Nat} {t : Tick P N}

def Certified : (N : Nat) → Tick P N → Prop
  | 0, _ => True
  | a+1, t => ∀ hn : 3 ≤ a+1, CorrectTick hn t

def defaultTick (P : Nat) : (N : Nat) → Tick P N
  | 0 => fun _ _ v => v
  | a+1 => if hn : 3 ≤ a+1 then adapt P (reference hn P) else fun _ _ v => v

theorem default_certified (P N : Nat) : Certified N (defaultTick P N) := by
  cases N with
  | zero => trivial
  | succ a =>
    intro hn
    rw [defaultTick, dite_eq_left hn]
    exact adapt_eq (reference_ok hn P)

theorem certified_adapt {f : Step a} (hn : 3 ≤ a+1) (hf : Equivalent hn P f) :
    Certified (a+1) (adapt P f) := fun _ => adapt_eq hf

def answersWith : (N : Nat) → Tick P N → Data m P N → Option (Answer N)
  | 0, _, _ => none
  | a+1, t, b => if hn : 3 ≤ a+1 then interpretWith hn t b else none

def evaluateWith (m P N : Nat) (t : Tick P N) (xs : List Bool) : Option (Answer N) :=
  (Encoding.Extra.Tape.fromList m (size m P N) ((N+5)*P) xs).bind (answersWith N t)

def evaluate (m P N : Nat) (xs : List Bool) : Option (Answer N) :=
  evaluateWith m P N (defaultTick P N) xs

theorem answersWith_eq (ht : Certified N t) (b : Data m P N) :
    answersWith N t b = (execute b).map Store.out := by
  rw [← MixedInput.answers_eq]
  cases N with
  | zero => rfl
  | succ a =>
    rw [answersWith, MixedInput.answers]
    split
    next hn => rw [interpretWith_eq hn (ht hn), MixedInput.interpret_eq]
    next => rfl

theorem agrees (ht : Certified N t) (m : Nat) (xs : List Bool) :
    evaluateWith m P N t xs = MixedInput.evaluate m P N xs := by
  rw [evaluateWith, MixedInput.evaluate]
  exact congrArg (fun g => Option.bind (Encoding.Extra.Tape.fromList m (size m P N) ((N+5)*P) xs) g)
    (funext fun b => (answersWith_eq ht b).trans (MixedInput.answers_eq b).symm)

/-- Even an arbitrary numerical implementation cannot turn a rejected input
    into a successful answer. The flag is the actual C222 DAG output. -/
theorem evaluateWith_flag (m P N : Nat) (t : Tick P N) (xs : List Bool) :
    (evaluateWith m P N t xs).isSome = true ↔
      xs.length = inputs m P N ∧ (circuit m P N).eval xs (flag m P N) = true := by
  rw [← MixedInput.evaluate_flag, evaluateWith, MixedInput.evaluate]
  cases Encoding.Extra.Tape.fromList m (size m P N) ((N+5)*P) xs with
  | none => rfl
  | some b =>
    cases N with
    | zero => rfl
    | succ a =>
      rw [Option.bind_some, Option.bind_some, answersWith, MixedInput.answers]
      split
      · simp only [interpretWith, MixedInput.interpret]
        split
        · split <;> rfl
        · rfl
      · rfl

theorem reject_iff (m P N : Nat) (t : Tick P N) (xs : List Bool) :
    evaluateWith m P N t xs = none ↔ xs.length ≠ inputs m P N ∨
      (circuit m P N).eval xs (flag m P N) = false := by
  have h := evaluateWith_flag m P N t xs
  rw [← Option.ne_none_iff_isSome] at h
  rw [← Bool.not_eq_true]
  grind

theorem evaluateWith_eq (ht : Certified N t) (m : Nat) (xs : List Bool) :
    evaluateWith m P N t xs = (parseBits m P N xs).bind fun ds =>
      (run (assignment m xs) (List.ofFn ds)).map Store.out :=
  (agrees ht m xs).trans (MixedInput.evaluate_eq m P N xs)

theorem evaluateWith_iff (ht : Certified N t) (m : Nat) (xs : List Bool) (y : Answer N) :
    evaluateWith m P N t xs = some y ↔ ∃ b : Data m P N, ∃ ds s,
      xs = List.ofFn b.bits ∧ Reads b ds ∧ 3 ≤ N ∧ run b.input (List.ofFn ds) = some s ∧ s.out = y := by
  rw [agrees ht, MixedInput.evaluate_iff]

/-- A replacement needs to agree at a single stage, not on every input or
    nonphysical row. All numerical hypotheses are discharged by the driver. -/
theorem replace_advance (hn : 3 ≤ a+1) {f : Step a} (hf : Equivalent hn P f)
    (m : Nat) (xs : List Bool) :
    evaluateWith m P (a+1) (adapt P f) xs = (parseBits m P (a+1) xs).bind fun ds =>
      (run (assignment m xs) (List.ofFn ds)).map Store.out :=
  evaluateWith_eq (certified_adapt hn hf) m xs

theorem evaluate_eq (m P N : Nat) (xs : List Bool) :
    evaluate m P N xs = (parseBits m P N xs).bind fun ds =>
      (run (assignment m xs) (List.ofFn ds)).map Store.out :=
  evaluateWith_eq (default_certified P N) m xs

theorem evaluate_iff (m P N : Nat) (xs : List Bool) (y : Answer N) :
    evaluate m P N xs = some y ↔ ∃ b : Data m P N, ∃ ds s,
      xs = List.ofFn b.bits ∧ Reads b ds ∧ 3 ≤ N ∧ run b.input (List.ofFn ds) = some s ∧ s.out = y :=
  evaluateWith_iff (default_certified P N) m xs y

#print axioms default_certified
#print axioms answersWith_eq
#print axioms agrees
#print axioms evaluateWith_flag
#print axioms reject_iff
#print axioms evaluateWith_eq
#print axioms evaluateWith_iff
#print axioms replace_advance
#print axioms evaluate_eq
#print axioms evaluate_iff

end CCV.MixedSchedule
