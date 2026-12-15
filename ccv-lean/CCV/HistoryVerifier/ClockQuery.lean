import CCV.HistoryVerifier.ClockSim
import CCV.HistoryVerifier.ClockStart

namespace CCV.HistoryVerifier.Clock
open CCV.Replay

variable {g : Gen} {params addr : List Bool} {U B : Nat} {b : Bool} {s t : State g}

/-- Unconditional totality, including malformed requests, overflow, bad
    replies and loops. Only the semantics of the original generator occurs
    on the right hand side of the correctness equivalence. -/
theorem total (g : Gen) (params addr : List Bool) (U : Nat) :
    ∃ out, Run (step g) (cost g) (U + width g params U) (initial g params addr U)
      (final g out) ∧ ∀ b, out = some b ↔
        Run g.step g.cost U (g.start params none addr) (g.stop (.lit b) []) := by
  let w := width g params U
  let i := 2 ^ w - 1
  have h := boot g params addr U
  by_cases ha : addr.length ≤ U
  · have load := load_addr (g := g) (p := params) (bits := word w i) (B := U + w)
      addr [] U ha (by simp)
    have hr : g.cost (g.start params none addr) + (List.replicate (U - addr.length) ()).length = U :=
      by rw [Gen.cost_start, List.length_replicate, Nat.add_sub_of_le ha]
    have hi : i < 2 ^ w := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
    obtain ⟨out, run, ok⟩ := simulate hr (Nat.le_refl (U + w)) hi
    refine ⟨out, h.trans (load.trans run), fun b => (ok b).trans ⟨Within.run, ?_⟩⟩
    exact fun r => cutoff r rfl
  · have reject := reject_addr (g := g) (p := params) (bits := word w i) (B := U + w)
      (r := List.replicate U ()) addr [] (by simpa using Nat.lt_of_not_ge ha) (by simp)
    exact ⟨none, h.trans reject, fun _ => ⟨by simp, fun r => False.elim (ha r.start_le)⟩⟩

private def Next (g : Gen) (t s : State g) : Prop := step g s = some t

private theorem accessible (r : Run (step g) (cost g) B s t) (ht : step g t = none) :
    Acc (Next g) s := by
  induction r with
  | refl =>
    constructor
    intro u hu
    unfold Next at hu
    rw [ht] at hu
    contradiction
  | cons h _ _ ih =>
    constructor
    intro u hu
    cases Option.some.inj (h.symm.trans hu)
    exact ih ht

private structure Running (g : Gen) where
  state : State g
  acc : Acc (Next g) state

private instance : WellFoundedRelation (Running g) where
  rel a b := Next g a.state b.state
  wf := by
    constructor
    rintro ⟨u, hu⟩
    induction hu with
    | intro v _ ih =>
      constructor
      intro z hz
      exact ih z.state hz

def read (g : Gen) : State g → Option (Option Bool)
  | .done out => some out
  | _ => none

@[simp] theorem read_final (g : Gen) (out : Option Bool) : read g (final g out) = some out := rfl

/-- The accessibility argument is erased. The executable follows the same
    microsteps as the bounded `Run`, with no additional fuel argument. -/
private def drive (g : Gen) (s : State g) (hs : Acc (Next g) s) : Option Bool :=
  match he : step g s with
  | none => (read g s).join
  | some u => drive g u (hs.inv he)
termination_by (⟨s, hs⟩ : Running g)
decreasing_by exact he

private theorem drive_terminal (r : Run (step g) (cost g) B s t) (ht : step g t = none)
    (hs : Acc (Next g) s) : drive g s hs = (read g t).join := by
  induction r with
  | refl =>
    rw [drive]
    split
    · rfl
    · rename_i he; rw [ht] at he; contradiction
  | cons h _ _ ih =>
    rw [drive]
    split
    · rename_i he; rw [h] at he; contradiction
    · rename_i u he
      cases Option.some.inj (h.symm.trans he)
      exact ih ht _

private theorem terminates (g : Gen) (params addr : List Bool) (U : Nat) :
    Acc (Next g) (initial g params addr U) := by
  obtain ⟨out, run, _⟩ := total g params addr U
  exact accessible run (final_step g out)

def query (g : Gen) (params addr : List Bool) (U : Nat) : Option Bool :=
  drive g (initial g params addr U) (terminates g params addr U)

theorem query_run_tight (g : Gen) (params addr : List Bool) (U : Nat) :
    Run (step g) (cost g) (U + width g params U) (initial g params addr U)
      (final g (query g params addr U)) := by
  obtain ⟨out, run, _⟩ := total g params addr U
  unfold query
  rw [drive_terminal run (final_step g out)]
  exact run

theorem query_run (g : Gen) (params addr : List Bool) (U : Nat) :
    Run (step g) (cost g) (budget g params U) (initial g params addr U)
      (final g (query g params addr U)) :=
  (query_run_tight g params addr U).mono (Nat.le_add_right ..)

theorem query_eq_some_iff : query g params addr U = some b ↔
    Run g.step g.cost U (g.start params none addr) (g.stop (.lit b) []) := by
  obtain ⟨out, run, ok⟩ := total g params addr U
  unfold query
  rw [drive_terminal run (final_step g out)]
  exact ok b

#print axioms total
#print axioms query
#print axioms query_run_tight
#print axioms query_run
#print axioms query_eq_some_iff

end CCV.HistoryVerifier.Clock
