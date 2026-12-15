import CCV.HistoryVerifier.Program

namespace CCV.HistoryVerifier.Prog
open Replay

variable {A : Type} {p : Prog A} {a : A} {b : Nat}

def Next (p : Prog A) (t s : p.Cfg) := p.step s = some t

theorem accessible {s t : p.Cfg} (r : Run p.step p.cost b s t) (ht : p.step t = none) :
    Acc p.Next s := by
  induction r with
  | refl =>
    constructor
    intro u h
    unfold Next at h
    rw [ht] at h; contradiction
  | cons e _ _ ih =>
    constructor
    intro u h
    cases Option.some.inj (e.symm.trans h)
    exact ih ht

theorem Runs.terminates (h : p.Runs b a) : Acc p.Next p.start := by
  obtain ⟨t, r, ht, _⟩ := h
  exact accessible r ht

private structure Running (p : Prog A) where
  state : p.Cfg
  acc : Acc p.Next state

private instance : WellFoundedRelation (Running p) where
  rel a b := p.Next a.state b.state
  wf := by
    constructor
    rintro ⟨u, h⟩
    induction h with
    | intro y _ ih =>
      constructor
      intro z hz
      exact ih z.state hz

/-- No clock on the outer search. Only the accessibility proof is
    erased. Neither the tape denotation nor the true execution is read. -/
def drive (p : Prog A) (s : p.Cfg) (h : Acc p.Next s) : Option A :=
  match e : p.step s with
  | none => p.read s
  | some t => drive p t (h.inv e)
termination_by (⟨s, h⟩ : Running p)
decreasing_by exact e

theorem drive_terminal {s t : p.Cfg} (r : Run p.step p.cost b s t) (ht : p.step t = none)
    (h : Acc p.Next s) : drive p s h = p.read t := by
  induction r with
  | refl =>
    rw [drive]
    split
    · rfl
    · rename_i e; rw [ht] at e; contradiction
  | cons e _ _ ih =>
    rw [drive]
    split
    · rename_i he; rw [e] at he; contradiction
    · rename_i u he
      cases Option.some.inj (e.symm.trans he)
      exact ih ht _

theorem Runs.drive_eq (h : p.Runs b a) (ht : Acc p.Next p.start) :
    drive p p.start ht = some a := by
  obtain ⟨_, r, hs, he⟩ := h
  rw [drive_terminal r hs, he]

#print axioms Runs.terminates
#print axioms Runs.drive_eq

end CCV.HistoryVerifier.Prog
