import CCV.Generator.Boot

namespace CCV.Generator.Boot

open CCV.Replay

variable {f g : Gen} {p x : List Bool} {s t : Cfg f g} {B : Nat}

def Next (p x : List Bool) (t s : Cfg f g) := next p x s = some t

theorem accessible (r : Run (next p x) live B s t) (ht : next p x t = none) :
    Acc (Next p x) s := by
  induction r with
  | refl =>
    constructor
    intro u h
    unfold Next at h
    rw [ht] at h
    contradiction
  | cons e _ _ ih =>
    constructor
    intro u h
    cases Option.some.inj (e.symm.trans h)
    exact ih ht

private structure Running (f g : Gen) (p x : List Bool) where
  state : Cfg f g
  acc : Acc (Next p x) state

private instance : WellFoundedRelation (Running f g p x) where
  rel a b := Next p x a.state b.state
  wf := by
    constructor
    rintro ⟨u, hu⟩
    induction hu with
    | intro v _ ih =>
      constructor
      intro z hz
      exact ih z.state hz

/-- Only `next` is executed. The accessibility certificate is proof-only. -/
def drive (p x : List Bool) (s : Cfg f g) (hs : Acc (Next p x) s) : Cfg f g :=
  match he : next p x s with
  | none => s
  | some u => drive p x u (hs.inv he)
termination_by (⟨s, hs⟩ : Running f g p x)
decreasing_by exact he

theorem drive_eq (r : Run (next p x) live B s t) (ht : next p x t = none)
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

def solve (f g : Gen) (p x addr : List Bool) (hs : Acc (Next p x) (start f g p addr)) :
    Option Bool :=
  match drive p x (start f g p addr) hs with
  | .eval u => answer u
  | .address _ => none

theorem solve_eq {addr root : List Bool} {v : Bool}
    (r : Run (next p x) live B (start f g p addr) (.eval (final g root v))) :
    solve f g p x addr (accessible r rfl) = some v := by
  unfold solve
  rw [drive_eq r rfl]
  rfl

#print axioms drive_eq
#print axioms solve_eq

end CCV.Generator.Boot
