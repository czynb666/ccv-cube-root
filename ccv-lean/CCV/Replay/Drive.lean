import CCV.Replay.Eval

namespace CCV.Replay

variable {g : Gen} {p x : List Bool} {s t : State g}

def Next (p x : List Bool) (t s : State g) : Prop := step p x s = some t

theorem accessible {budget : Nat} (r : Segment p x budget s t) (ht : step p x t = none) :
    Acc (Next p x) s := by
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

private structure Running (g : Gen) (p x : List Bool) where
  state : State g
  acc : Acc (Next p x) state

private instance : WellFoundedRelation (Running g p x) where
  rel a b := Next p x a.state b.state
  wf := by
    constructor
    rintro ⟨u, hu⟩
    induction hu with
    | intro v _ ih =>
      constructor
      intro z hz
      exact ih z.state hz

/-- Execute only `step`. Accessibility is a proof erased by Lean; no work
    tape stores a clock, the DAG or a fuel argument. -/
def drive (p x : List Bool) (s : State g) (hs : Acc (Next p x) s) : State g :=
  match he : step p x s with
  | none => s
  | some u => drive p x u (hs.inv he)
termination_by (⟨s, hs⟩ : Running g p x)
decreasing_by exact he

theorem drive_terminal {budget : Nat} (r : Segment p x budget s t) (ht : step p x t = none)
    (hs : Acc (Next p x) s) : drive p x s hs = t := by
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

def answer (s : State g) : Option Bool :=
  match s.pc, s.past with
  | .back v, [] => some v
  | _, _ => none

/-- Raw interface: the root is a charged binary stack, not a natural-number
    register. The termination certificate carries no computational data. -/
def solve (g : Gen) (p x root : List Bool) (ht : Acc (Next p x) (initial g root)) : Option Bool :=
  answer (drive p x (initial g root) ht)

namespace Implements

variable {d : Dag} {w space i : Nat}

theorem terminates (h : Implements g p d w space) (x : List Bool) (hi : i < d.size) :
    Acc (Next p x) (initial g (word w i)) := accessible (h.run x hi) (final_step _ _ _ _)

theorem solve_eq (h : Implements g p d w space) (x : List Bool) (hi : i < d.size) :
    solve g p x (word w i) (h.terminates x hi) = some (d.eval x i) := by
  unfold solve
  rw [drive_terminal (h.run x hi) (final_step _ _ _ _)]
  rfl

end Implements

#print axioms drive_terminal
#print axioms Implements.solve_eq

end CCV.Replay
