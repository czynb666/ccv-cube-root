import CCV.Lift.MixedExpr

namespace CCV.Lift.Mixed

open CCV.Model

/-- Analysis data only. No field of this type occurs in an arithmetic row. -/
structure Ticket (N : Nat) (V : Type) where
  tag : Val N
  C : V
  D : V

variable {N : Nat} {V : Type} (A : Ops N V)

namespace Ops

def positive (x : V) : Prop := A.scale x A.I = x ∧ A.le (A.num 0) x ∧ x ≠ A.num 0

/-- Full-support cone: Q in the positive direction, P in the negative. -/
def cone (E : Fin N → V) (c : V) : Prop :=
  ∃ w : Fin N → V, (∀ i, w i = A.num 0 ∨ A.positive (w i)) ∧
    (∃ i j, i ≠ j ∧ A.positive (w i) ∧ A.positive (w j)) ∧
    c = A.scale (A.inv A.sigma) ((List.finRange N).foldl
      (fun s i => A.add s (A.scale (w i) (E i))) (A.num 0))

def delta (c : V) := A.scale A.sigma (A.det c)

def fullSlots (ell : Fin N → V → V) (c : V) : List V :=
  let a := (List.finRange N).foldl (fun s i => A.max s (ell i c)) (A.num 0)
  [a, A.scale (A.delta c) (A.inv a)]

def loss (b : Bool) (c : Ticket N V) : V := if b then c.C else c.D

def slots (c : Ticket N V) : List V :=
  match c.tag with
  | .bit b => [loss b c]
  | .plane .top => A.fullSlots A.ellP c.C
  | .plane .bot => A.fullSlots A.ellQ c.D
  | .plane (.atom i) => [A.ellP i c.C, A.ellQ i c.D]

def collect (cs : List (Ticket N V)) := cs.flatMap A.slots

def shape (c : Ticket N V) : Prop :=
  match c.tag with
  | .bit b => A.positive (loss b c)
  | .plane .top => A.cone A.Q c.C
  | .plane .bot => A.cone A.P c.D
  | .plane (.atom i) => ∃ x y, A.positive x ∧ A.positive y ∧
      c.C = A.scale x (A.P i) ∧ c.D = A.scale y (A.Q i)

def bound (s t a c : V) : Prop := A.le (A.compress s a) (A.scale t c)

def multiplier (R : V) (u : Val N) := A.scale (A.inv R) (A.factor u)

def typed (u : Val N) (a : V) : Prop :=
  match u with
  | .bit _ => A.positive a
  | .plane _ => True

theorem slots_length (c : Ticket N V) :
    (A.slots c).length = match c.tag with | .bit _ => 1 | .plane _ => 2 := by
  unfold slots
  rcases c.tag with _ | (_ | _ | _) <;> rfl

end Ops

structure Formed (c : Ticket N V) : Prop where
  pos : A.onSupport (A.proj c.tag) c.C
  neg : A.onSupport (A.compl (A.proj c.tag)) c.D
  shape : A.shape c
  positive : ∀ x ∈ A.slots c, A.positive x

/-- The two bounds are on *compressions*, not inverses of compressions. -/
structure Cert (R : V) (u : Val N) (a : V) (c : Ticket N V) : Prop where
  tag : c.tag = u
  form : Formed A c
  pd : A.onSupport A.I a
  typed : A.typed u a
  pos : A.bound (A.proj u) (A.inv R) (A.inv a) c.C
  neg : A.bound (A.compl (A.proj u)) (A.multiplier R u) a c.D

namespace Ops

def initial (u : Val N) : Ticket N V :=
  ⟨u, A.proj u, A.scale (A.inv (A.factor u)) (A.compl (A.proj u))⟩

def charge (c : Ticket N V) : Ticket N V :=
  ⟨c.tag, A.add c.C (A.initial c.tag).C, A.add c.D (A.initial c.tag).D⟩

def relabel (f : Fin N → Fin N) (u : Plane N) (c : Ticket N V) : Ticket N V :=
  ⟨.plane (u.permute f), A.perm f c.C, A.perm f c.D⟩

def flip (b : Bool) (c : Ticket N V) : Ticket N V := ⟨.bit (!b), c.D, c.C⟩

def dual (u : Plane N) (c : Ticket N V) : Ticket N V :=
  ⟨.plane u.dual, A.hat c.D, A.hat c.C⟩

def parallel (c d : V) := A.pinv (A.add (A.pinv c) (A.pinv d))

def lower (u : Val N) (c d : Ticket N V) : Ticket N V :=
  ⟨u, A.compress (A.proj u) (A.add c.C d.C), A.parallel c.D d.D⟩

def upper (u : Val N) (c d : Ticket N V) : Ticket N V :=
  ⟨u, A.parallel c.C d.C, A.compress (A.compl (A.proj u)) (A.add c.D d.D)⟩

def bitTicket (b : Bool) (x : V) : Ticket N V :=
  ⟨.bit b, if b then x else A.num 0, if b then A.num 0 else x⟩

def packed (i j : Fin N) (b e : Bool) (c d : Ticket N V) : Ticket N V :=
  let x := loss b c
  let y := loss e d
  let cd := match b, e with
    | true, true =>
        (A.scale (A.inv A.sigma) (A.add (A.scale y (A.Q i)) (A.scale x (A.Q j))), A.num 0)
    | false, false => (A.num 0, A.scale (A.inv A.sigma) (A.pack i j x y))
    | true, false => (A.scale x (A.P i), A.scale y (A.Q i))
    | false, true => (A.scale y (A.P j), A.scale x (A.Q j))
  ⟨.plane (Plane.pack i j b e), cd.1, cd.2⟩

def splitLosses (i : Fin N) (u : Plane N) (c : Ticket N V) : V × V :=
  match u with
  | .top =>
    let r := A.ellP i c.C
    (r, A.scale (A.delta c.C) (A.inv r))
  | .bot =>
    let r := A.ellQ i c.D
    (A.scale (A.delta c.D) (A.inv r), r)
  | .atom j =>
    let x := A.ellP j c.C
    let y := A.ellQ j c.D
    if i = j then (x, y) else (y, x)

def splitLeft (i : Fin N) (u : Plane N) (c : Ticket N V) :=
  A.bitTicket (Plane.split i u).1 (A.splitLosses i u c).1

def splitRight (i : Fin N) (u : Plane N) (c : Ticket N V) :=
  A.bitTicket (Plane.split i u).2 (A.splitLosses i u c).2

theorem slots_bit (b : Bool) (x : V) : A.slots (A.bitTicket b x) = [x] := by
  cases b <;> rfl

theorem slots_split (i : Fin N) (u : Plane N) (c : Ticket N V) :
    A.collect [A.splitLeft i u c, A.splitRight i u c] =
      [(A.splitLosses i u c).1, (A.splitLosses i u c).2] := by
  simp [collect, splitLeft, splitRight, slots_bit]

theorem slots_split_atom (i j : Fin N) (c : Ticket N V) (hc : c.tag = .plane (.atom j)) :
    (A.collect [A.splitLeft i (.atom j) c, A.splitRight i (.atom j) c]).Perm (A.slots c) := by
  rw [slots_split, slots, hc]
  by_cases hij : i = j
  · simp [splitLosses, hij]
  · simp only [splitLosses, ite_eq_right hij]
    exact .swap ..

theorem slots_flip (b : Bool) (c : Ticket N V) (hc : c.tag = .bit b) :
    A.slots (flip b c) = A.slots c := by
  rw [slots, slots, hc]
  cases b <;> rfl

end Ops

#print axioms Ops.slots_length
#print axioms Ops.slots_split
#print axioms Ops.slots_split_atom
#print axioms Ops.slots_flip

end CCV.Lift.Mixed
