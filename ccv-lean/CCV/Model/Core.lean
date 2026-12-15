import CCV.Model.Machine
import CCV.Model.Plane

namespace CCV.Model

inductive Val (N : Nat) where
  | bit (b : Bool)
  | plane (u : Plane N)
  deriving DecidableEq

/-- All labels use a common `Fin N`. A permutation is supplied as a total table;
the evaluator checks injectivity. Port addresses and use counts are unchecked syntax. -/
inductive Gate (N : Nat) where
  | pad
  | input (i : Nat)
  | const (b : Bool)
  | drop (p : Nat)
  | copy (p : Nat)
  | neg (p : Nat)
  | cmp (p q : Nat)
  | load (u : Plane N)
  | dual (p : Nat)
  | perm (f : Fin N → Fin N) (p : Nat)
  | meetJoin (p q : Nat)
  | pack (i j : Fin N) (p q : Nat)
  | split (i : Fin N) (p : Nat)

variable {N : Nat}

def Gate.refs : Gate N → List Nat
  | .input _ | .const _ | .pad | .load _ => []
  | .drop p | .copy p | .neg p | .dual p | .perm _ p | .split _ p => [p]
  | .cmp p q | .meetJoin p q | .pack _ _ p q => [p, q]

def Gate.isCmp : Gate N → Bool
  | .cmp .. => true
  | _ => false

def Gate.eval (g : Gate N) (x : Nat → Bool) (v : Nat → Option (Val N)) :
    Option (Option (Val N) × Option (Val N)) :=
  match g with
  | .pad => some (none, none)
  | .input i => some (some (.bit (x i)), none)
  | .const b => some (some (.bit b), none)
  | .load u => some (some (.plane u), none)
  | .drop p => (v p).map fun _ => (none, none)
  | .copy p => (v p).map fun a => (some a, none)
  | .neg p =>
    match v p with
    | some (.bit b) => some (some (.bit (!b)), none)
    | _ => none
  | .cmp p q =>
    match v p, v q with
    | some (.bit b), some (.bit c) => some (some (.bit (b && c)), some (.bit (b || c)))
    | _, _ => none
  | .dual p =>
    match v p with
    | some (.plane u) => some (some (.plane u.dual), none)
    | _ => none
  | .perm f p =>
    if ((List.finRange N).map f).Nodup then
      match v p with
      | some (.plane u) => some (some (.plane (Plane.permute f u)), none)
      | _ => none
    else none
  | .meetJoin p q =>
    match v p, v q with
    | some (.plane u), some (.plane w) =>
      some (some (.plane (u.meet w)), some (.plane (u.join w)))
    | _, _ => none
  | .pack i j p q =>
    if i ≠ j then
      match v p, v q with
      | some (.bit b), some (.bit c) => some (some (.plane (Plane.pack i j b c)), none)
      | _, _ => none
    else none
  | .split i p =>
    match v p with
    | some (.plane u) =>
      let bc := Plane.split i u
      some (some (.bit bc.1), some (.bit bc.2))
    | _ => none

def step (x : Nat → Bool) (s : Store (Val N)) (g : Gate N) : Option (Store (Val N)) :=
  s.commit g.refs (g.eval x s.out)

def run (x : Nat → Bool) (gs : List (Gate N)) : Option (Store (Val N)) :=
  gs.foldlM (step x) Store.empty

theorem run_append (x : Nat → Bool) (gs hs : List (Gate N)) :
    run x (gs ++ hs) = (run x gs).bind (fun s => hs.foldlM (step x) s) := by
  simp [run, List.foldlM_append]

theorem run_snoc (x : Nat → Bool) (gs : List (Gate N)) (g : Gate N) :
    run x (gs ++ [g]) = (run x gs).bind (fun s => step x s g) := by
  simp [run_append]

theorem run_history {x} {gs hs : List (Gate N)} {s t p} (h : run x gs = some s)
    (k : run x (gs ++ hs) = some t) (hp : p < 2 * s.time) : t.out p = s.out p := by
  rw [run_append, h] at k
  exact Store.fold_history Gate.refs (fun g => g.eval x) (gs := hs) k hp

end CCV.Model
