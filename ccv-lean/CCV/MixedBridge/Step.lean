import CCV.MixedBridge.Bank
import CCV.MixedBridge.Run
import CCV.MixedTail.Budget

namespace CCV.MixedBridge
open MixedSchedule Sharing Slots

abbrev Ports := MixedSeries.System MixedClear.Port

def stepB (P k : Nat) (x : Ports) (src : Bus) : Build Bus :=
  let N := k+1
  let w := width P N
  seqB (MixedTail.codesB (coords P N) (degree P N) (precision P k) (MixedSchedule.bits P N)
    w x (wordsIn w src)) fun z => pureB (flatten w z)

def stepN (P k : Nat) := MixedTail.codesN (coords P (k+1)) (degree P (k+1)) (precision P k)
  (MixedSchedule.bits P (k+1)) (width P (k+1))

def stepD (P k : Nat) := MixedTail.codesD (coords P (k+1)) (degree P (k+1)) (precision P k)
  (MixedSchedule.bits P (k+1)) (width P (k+1))

theorem step_size (P k a : Nat) (x : Ports) (src : Bus) :
    (stepB P k x src a).size = stepN P k := by
  simp only [stepB,seqB,pureB,MixedTail.codesB_size,Nat.add_zero,stepN]

def stepOut (P k a : Nat) : Bus :=
  flatten (width P (k+1)) (MixedTail.ports (coords P (k+1)) (degree P (k+1))
    (precision P k) (MixedSchedule.bits P (k+1)) (width P (k+1))
    (a + MixedClear.runN (variables P (k+1)) (precision P k)))

theorem step_out (P k a : Nat) (x : Ports) (src : Bus) :
    (stepB P k x src a).out = stepOut P k a := by
  simp only [stepB,seqB,pureB,MixedTail.codesB_out,stepOut,variables]

variable {P k j a d : Nat} {hn : 3 ≤ k+1} {rs : List (Mix.Node (k+1))} {f : Tape P (k+1)}
  {u : Trace} {ρ : Env} {src : Bus} {x : Ports}

def FractionsAt (u : Trace) (ρ : Env) (a d j : Nat) (rs : List (Mix.Node (k+1)))
    (f : Tape P (k+1)) (x : Ports) :=
  MixedClear.Inputs u ρ a d (variables P (k+1)) (precision P k) x (entries P k j rs f)

/-- Finite gates from fraction buses and the old tape to the next tape.
    No assumptions about denominators, intermediate widths or rounding. -/
theorem step_spec (hj : j < stages P) (hp : rs.length ≤ pad P)
    (hs : AtStage hn P j rs (load f))
    (hz : ∀ i, rs.length ≤ i → load f i = Spin.Coordinates.encode (Spin.scalar 0))
    (hf : Route.TapeWires u ρ a d f src) (hx : FractionsAt u ρ a d j rs f x) :
    Spec u a (stepB P k x src) (stepN P k) (fun out =>
      Route.TapeWires u ρ (a+stepN P k) (d+stepD P k) (integerTick P k j rs f) out) := by
  obtain ⟨hr,hb⟩ := coefficients (Nat.le_of_lt hj) hp hs
  have ho := (MixedTensor.stage hs (P := pad P) (Nat.le_max_left ..) hp).1
  have h := MixedTail.codes_spec (p := MixedSchedule.bits P (k+1)) hb hr ho hx (rep_words hf)
  apply SeriesDag.matrixAlias_spec h
  intro z hz'
  rw [← unmasked_tick hj hp hs hz]
  exact rep_flatten (by unfold MixedTail.outWidth MixedTail.temp; omega) hz'

variable {m : Nat} {b : Encoding.Extra.Mixed.Data m P (k+1)}

def realTape (hn : 3 ≤ k+1) (b : Encoding.Extra.Mixed.Data m P (k+1)) :=
  frame hn (integerTick P k) b

theorem physical_step (ha : MixedInput.ok b = true) (hj : j < stages P)
    (hf : Route.TapeWires u ρ a d (realTape hn b j) src)
    (hx : FractionsAt u ρ a d j (MixedInput.assembled b) (realTape hn b j) x) :
    Spec u a (stepB P k x src) (stepN P k) (fun out =>
      Route.TapeWires u ρ (a+stepN P k) (d+stepD P k) (realTape hn b (j+1)) out) := by
  have ht := integer_correct hn P
  have h := old_stage hn ht ha (Nat.le_of_lt hj)
  exact step_spec hj (row_capacity ha) h
    (fun _ hi => old_outside hn ht ha (Nat.le_of_lt hj) hi) hf hx

#print axioms step_size
#print axioms step_out
#print axioms step_spec
#print axioms physical_step

end CCV.MixedBridge
