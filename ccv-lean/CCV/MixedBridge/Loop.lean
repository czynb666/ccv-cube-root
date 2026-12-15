import CCV.MixedBridge.Step
import CCV.MixedSchedule.Outputs

namespace CCV.MixedBridge
open MixedSchedule Sharing

abbrev Producer := Nat → Bus → Build Ports

/-- The producer sees only the public stage and the previous tape's pin map.
    Its own size may vary with the stage, but not with tape contents. -/
def loop (P k : Nat) (make : Producer) (src : Bus) : Nat → Build Bus
  | 0 => pureB src
  | j+1 => seqB (loop P k make src j) fun prior =>
      seqB (make j prior) fun x => stepB P k x prior

def loopN (P k : Nat) (N : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => loopN P k N j + (N j + stepN P k)

variable {P k m j t a d D : Nat} {make : Producer} {N : Nat → Nat} {src : Bus}
  {hn : 3 ≤ k+1} {b : Encoding.Extra.Mixed.Data m P (k+1)} {u : Trace} {ρ : Env}

theorem loop_size (h : ∀ j p a, (make j p a).size = N j) :
    (loop P k make src j a).size = loopN P k N j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [loop,loopN,seqB,ih,h,step_size]

theorem loop_size_le (h : ∀ i, i < j → N i ≤ t) : loopN P k N j ≤ j*(t+stepN P k) := by
  induction j with
  | zero => rw [Nat.zero_mul]; exact Nat.le_refl _
  | succ j ih =>
    rw [loopN,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (Nat.add_le_add_right (h j (by omega)) _)

def ProducerSpec (hn : 3 ≤ k+1) (b : Encoding.Extra.Mixed.Data m P (k+1))
    (make : Producer) (u : Trace) (ρ : Env) (a d D : Nat) (N : Nat → Nat) : Prop :=
  ∀ j, j < stages P → ∀ a' d' src, a ≤ a' → d ≤ d' →
    Route.TapeWires u ρ a' d' (realTape hn b j) src →
    Spec u a' (make j src) (N j) (FractionsAt u ρ (a'+N j) (d'+D) j
      (MixedInput.assembled b) (realTape hn b j))

theorem loop_spec (ha : MixedInput.ok b = true) (hj : j ≤ stages P)
    (hm : ProducerSpec hn b make u ρ a d D N)
    (hf : Route.TapeWires u ρ a d (realTape hn b 0) src) :
    Spec u a (loop P k make src j) (loopN P k N j) (fun out =>
      Route.TapeWires u ρ (a+loopN P k N j) (d+j*(D+stepD P k)) (realTape hn b j) out) := by
  induction j with
  | zero =>
    rw [loop,loopN,Nat.zero_mul]
    exact Spec.pure hf
  | succ j ih =>
    rw [loop,loopN,Nat.succ_mul,← Nat.add_assoc a,← Nat.add_assoc d,
      ← Nat.add_assoc (a+loopN P k N j),← Nat.add_assoc (d+j*(D+stepD P k))]
    refine Spec.seq (ih (Nat.le_of_lt hj)) ?_
    intro prior hp
    refine Spec.seq (hm j hj _ _ prior (Nat.le_add_right _ _) (Nat.le_add_right _ _) hp) ?_
    intro x hx
    exact physical_step ha hj (hp.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hx

#print axioms loop_size
#print axioms loop_size_le
#print axioms loop_spec

end CCV.MixedBridge
