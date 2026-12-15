import CCV.MixedSchedule.InitialGraph
import CCV.MixedSchedule.Readout
import CCV.MixedSchedule.Execute

namespace CCV.MixedSchedule

open Model Encoding.Extra.Mixed
open MixedInput (ok output readKind assembled)

variable {m P a N : Nat} (hn : 3 ≤ a+1) {t : Tick P (a+1)}

/-- Unlike `frame`, seed the clock with the actual DAG pins. -/
def physical (t : Tick P (a+1)) (b : Data m P (a+1)) (j : Nat) : Tape P (a+1) :=
  clock t (assembled b) (Startup.delivered hn b) j

theorem physical_eq (t : Tick P (a+1)) {b : Data m P (a+1)} (ha : ok b = true) (j : Nat) :
    physical hn t b j = frame hn t b j := by
  rw [physical, Startup.delivered_eq hn ha]; rfl

theorem physical_stage (ht : CorrectTick hn t) {b : Data m P (a+1)} (ha : ok b = true)
    {j : Nat} (hj : j ≤ stages P) :
    AtStage hn P j (assembled b) (load (physical hn t b j)) := by
  rw [physical_eq hn t ha]
  exact old_stage hn ht ha hj

def oneHot (t : Tick P (a+1)) (b : Data m P (a+1)) (p : Nat) (u : Val (a+1)) : Bool :=
  if ok b then
    match readKind P (output b) p with
    | none => false
    | some k => (Readout.decoder P u).eval
        (Readout.pins k (Route.cell b (physical hn t b (stages P)) p))
  else false

theorem oneHot_iff (ht : CorrectTick hn t) (b : Data m P (a+1)) (p : Nat) (u : Val (a+1)) :
    oneHot hn t b p u = true ↔ ∃ s, execute b = some s ∧ s.out p = some u := by
  cases ha : ok b with
  | false => simp [oneHot, ha, (MixedInput.flag_reject b).mp ha]
  | true =>
    obtain ⟨s,hs⟩ := accepted_run ha
    have hex : execute b = some s :=
      execute_iff.mpr ⟨MixedInput.records b,(MixedInput.accepted ha).1,hn,hs⟩
    simp [oneHot, ha, physical_eq hn t ha, hex]
    rw [← terminal_eq hn ht ha hs, terminal]
    cases readKind P (output b) p with
    | none => simp
    | some k =>
      rw [Option.map_some, Option.some.injEq]
      exact Readout.decoder_eval k _ u

/-- Length, dimension, archive-presence and static acceptance faults all
    return false on every value line. The separate flag distinguishes absence. -/
def answerBit (m P : Nat) : (N : Nat) → Tick P N → List Bool → Nat → Val N → Bool
  | 0, _, _, _, _ => false
  | a+1, t, xs, p, u =>
    if h : 3 ≤ a+1 then
      match Encoding.Extra.Tape.fromList m (size m P (a+1)) (((a+1)+5)*P) xs with
      | none => false
      | some b => oneHot h t b p u
    else false

theorem answerBit_iff {s : Tick P N} (hs : Certified N s) (m : Nat) (xs : List Bool)
    (p : Nat) (u : Val N) :
    answerBit m P N s xs p u = true ↔ ∃ b : Data m P N, ∃ ds z,
      xs = List.ofFn b.bits ∧ Reads b ds ∧ 3 ≤ N ∧ run b.input (List.ofFn ds) = some z ∧ z.out p = some u := by
  cases N with
  | zero => simp [answerBit]
  | succ a =>
    rw [answerBit]
    split
    next hn =>
      constructor
      · intro h
        split at h
        next => contradiction
        next b hb =>
          obtain ⟨z,hz,ho⟩ := (oneHot_iff hn (hs hn) b _ _).mp h
          obtain ⟨ds,hd,_,he⟩ := execute_iff.mp hz
          exact ⟨b,ds,z,Encoding.Extra.Tape.fromList_iff.mp hb,hd,hn,he,ho⟩
      · rintro ⟨b,ds,z,hb,hr,_,he,ho⟩
        rw [Encoding.Extra.Tape.fromList_iff.mpr hb]
        exact (oneHot_iff hn (hs hn) b _ _).mpr ⟨z,execute_iff.mpr ⟨ds,hr,hn,he⟩,ho⟩
    next hn => simp [hn]

theorem bit_agrees {s : Tick P N} (hs : Certified N s) (m : Nat) (xs : List Bool)
    (p : Nat) (u : Val N) :
    answerBit m P N s xs p u = true ↔ (evaluateWith m P N s xs).bind (fun y => y p) = some u := by
  rw [answerBit_iff hs, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨b,ds,z,hb,hr,hn,he,ho⟩
    exact ⟨z.out,(evaluateWith_iff hs m xs _).mpr ⟨b,ds,z,hb,hr,hn,he,rfl⟩,ho⟩
  · rintro ⟨y,hy,ho⟩
    obtain ⟨b,ds,z,hb,hr,hn,he,rfl⟩ := (evaluateWith_iff hs m xs _).mp hy
    exact ⟨b,ds,z,hb,hr,hn,he,ho⟩

theorem replace_bit (hn : 3 ≤ a+1) {f : Step a} (hf : Equivalent hn P f) (m : Nat)
    (xs : List Bool) (p : Nat) (u : Val (a+1)) :
    answerBit m P (a+1) (adapt P f) xs p u = true ↔ ∃ b : Data m P (a+1), ∃ ds z,
      xs = List.ofFn b.bits ∧ Reads b ds ∧ run b.input (List.ofFn ds) = some z ∧ z.out p = some u := by
  rw [answerBit_iff (certified_adapt hn hf)]
  simp only [and_iff_right hn]

#print axioms physical_stage
#print axioms oneHot_iff
#print axioms answerBit_iff
#print axioms bit_agrees
#print axioms replace_bit

end CCV.MixedSchedule
