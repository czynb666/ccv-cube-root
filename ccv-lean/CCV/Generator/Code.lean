import CCV.Replay.GenCore

namespace CCV.Generator

open CCV.Replay

/-- The entire observation alphabet; no sizes, costs, or stack tails. -/
structure View where
  q : Option Bool
  param : Option Bool
  main : Option Bool
  aux : Option Bool

structure Store where
  rest : List Bool
  main : List Bool
  aux : List Bool

def Store.view (s : Store) (q : Option Bool) : View :=
  ⟨q, s.rest.head?, s.main.head?, s.aux.head?⟩

def Store.cost (s : Store) := s.main.length + s.aux.length

structure Tick where
  move : Gen.Move
  main : Gen.Edit
  aux : Gen.Edit

def Tick.apply (t : Tick) (p : List Bool) (s : Store) : Store :=
  ⟨t.move.read p s.rest, t.main.apply s.main, t.aux.apply s.aux⟩

def Tick.idle : Tick := ⟨.stay, .keep, .keep⟩

inductive Cmd where
  | act (f : View → Tick)
  | seq (a b : Cmd)
  | branch (f : View → Bool) (a b : Cmd)
  | loop (f : View → Bool) (body : Cmd)

def Cmd.skip : Cmd := .act (fun _ => .idle)

/-- Structured execution. A finite derivation of a loop must exit on an
    observed false test; no counter, budget or fuel is passed to the code. -/
inductive Exec (p : List Bool) (q : Option Bool) (S : Nat) : Cmd → Store → Store → Prop where
  | act {f : View → Tick} {s : Store} (hs : s.cost ≤ S)
      (ht : ((f (s.view q)).apply p s).cost ≤ S) :
      Exec p q S (.act f) s ((f (s.view q)).apply p s)
  | seq {a b s t u} (h : Exec p q S a s t) (k : Exec p q S b t u) :
      Exec p q S (.seq a b) s u
  | yes {f : View → Bool} {a b} {s t : Store} (he : f (s.view q) = true)
      (h : Exec p q S a s t) : Exec p q S (.branch f a b) s t
  | no {f : View → Bool} {a b} {s t : Store} (he : f (s.view q) = false)
      (h : Exec p q S b s t) : Exec p q S (.branch f a b) s t
  | stop {f : View → Bool} {a} {s : Store} (he : f (s.view q) = false)
      (hs : s.cost ≤ S) : Exec p q S (.loop f a) s s
  | more {f : View → Bool} {a} {s t u : Store} (he : f (s.view q) = true)
      (h : Exec p q S a s t) (k : Exec p q S (.loop f a) t u) :
      Exec p q S (.loop f a) s u

inductive Prog where
  | ret (tag : Tag)
  | pre (c : Cmd) (k : Prog)
  | branch (f : View → Bool) (a b : Prog)

inductive Done (p : List Bool) (q : Option Bool) (S : Nat) :
    Prog → Store → Tag → List Bool → Prop where
  | ret {r out : List Bool} {tag} (h : out.length ≤ S) :
      Done p q S (.ret tag) ⟨r, out, []⟩ tag out
  | pre {c k s t tag out} (h : Exec p q S c s t) (hk : Done p q S k t tag out) :
      Done p q S (.pre c k) s tag out
  | yes {f : View → Bool} {a b} {s : Store} {tag out} (he : f (s.view q) = true)
      (h : Done p q S a s tag out) : Done p q S (.branch f a b) s tag out
  | no {f : View → Bool} {a b} {s : Store} {tag out} (he : f (s.view q) = false)
      (h : Done p q S b s tag out) : Done p q S (.branch f a b) s tag out

variable {p : List Bool} {q : Option Bool} {S T : Nat} {c : Cmd} {s t : Store}
  {a : Prog} {tag : Tag} {out : List Bool}

theorem Exec.skip (hs : s.cost ≤ S) : Exec p q S .skip s s := .act hs hs

theorem Exec.start_le (h : Exec p q S c s t) : s.cost ≤ S := by
  induction h <;> assumption

theorem Exec.end_le (h : Exec p q S c s t) : t.cost ≤ S := by
  induction h <;> assumption

theorem Exec.mono (h : Exec p q S c s t) (le : S ≤ T) : Exec p q T c s t := by
  induction h with
  | act hs ht => exact .act (Nat.le_trans hs le) (Nat.le_trans ht le)
  | seq _ _ ih ik => exact .seq ih ik
  | yes e _ ih => exact .yes e ih
  | no e _ ih => exact .no e ih
  | stop e hs => exact .stop e (Nat.le_trans hs le)
  | more e _ _ ih ik => exact .more e ih ik

theorem Done.start_le (h : Done p q S a s tag out) : s.cost ≤ S := by
  induction h with
  | pre h _ _ => exact h.start_le
  | _ => assumption

theorem Done.mono (h : Done p q S a s tag out) (le : S ≤ T) : Done p q T a s tag out := by
  induction h with
  | ret h => exact .ret (Nat.le_trans h le)
  | pre h _ ih => exact .pre (h.mono le) ih
  | yes e _ ih => exact .yes e ih
  | no e _ ih => exact .no e ih

#print axioms Exec.mono
#print axioms Done.mono

end CCV.Generator
