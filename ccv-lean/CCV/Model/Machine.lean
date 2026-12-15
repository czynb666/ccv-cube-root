import Init

namespace CCV.Model

/-- The output archive survives consumption. Record `t` reserves slots `2*t, 2*t+1`. -/
structure Store (α : Type) where
  time : Nat
  out : Nat → Option α
  used : List Nat

namespace Store

variable {α : Type}

def empty : Store α := ⟨0, fun _ => none, []⟩

def push (s : Store α) (ps : List Nat) (ys : Option α × Option α) : Store α where
  time := s.time + 1
  out p := if p = 2 * s.time then ys.1 else if p = 2 * s.time + 1 then ys.2 else s.out p
  used := s.used ++ ps

/-- The evaluator returns `none` for a missing or ill-typed argument. A successful
discard or padding record, in contrast, returns `some (none, none)`. -/
def commit (s : Store α) (ps : List Nat) (ys : Option (Option α × Option α)) :
    Option (Store α) :=
  if (s.used ++ ps).Nodup ∧ ∀ p ∈ ps, p < 2 * s.time then ys.map (s.push ps) else none

@[simp] theorem push_time (s : Store α) (ps ys) : (s.push ps ys).time = s.time + 1 := rfl

@[simp] theorem push_used (s : Store α) (ps ys) : (s.push ps ys).used = s.used ++ ps := rfl

@[simp] theorem push_left (s : Store α) (ps ys) : (s.push ps ys).out (2 * s.time) = ys.1 := by
  simp [push]

@[simp] theorem push_right (s : Store α) (ps ys) :
    (s.push ps ys).out (2 * s.time + 1) = ys.2 := by
  simp [push]

theorem push_old (s : Store α) (ps ys) {p : Nat} (hp : p < 2 * s.time) :
    (s.push ps ys).out p = s.out p := by
  simp [push, Nat.ne_of_lt hp, Nat.ne_of_lt (Nat.lt_succ_of_lt hp)]

theorem commit_some_iff {s t : Store α} {ps ys} : s.commit ps ys = some t ↔
    (s.used ++ ps).Nodup ∧ (∀ p ∈ ps, p < 2 * s.time) ∧
      ∃ z, ys = some z ∧ t = s.push ps z := by
  unfold commit
  split
  · rename_i h
    rw [Option.map_eq_some_iff]
    exact ⟨fun ⟨z, hz, he⟩ => ⟨h.1, h.2, z, hz, he.symm⟩,
      fun ⟨_, _, z, hz, he⟩ => ⟨z, hz, he.symm⟩⟩
  · rename_i h
    exact iff_of_false (by simp) (fun ⟨hn, hp, _⟩ => h ⟨hn, hp⟩)

theorem fold_history {γ : Type} (refs : γ → List Nat)
    (eval : γ → (Nat → Option α) → Option (Option α × Option α))
    {s t : Store α} {gs : List γ} {p : Nat}
    (h : gs.foldlM (fun a g => a.commit (refs g) (eval g a.out)) s = some t)
    (hp : p < 2 * s.time) : t.out p = s.out p := by
  induction gs generalizing s with
  | nil => simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h; subst t; rfl
  | cons g gs ih =>
    rw [List.foldlM_cons] at h
    cases hc : s.commit (refs g) (eval g s.out) with
    | none => simp [hc] at h
    | some u =>
      simp only [hc, Option.bind_eq_bind, Option.bind_some] at h
      obtain ⟨_, _, z, _, rfl⟩ := commit_some_iff.mp hc
      exact (ih h (by simp; omega)).trans (push_old _ _ _ hp)

end Store

/-- A `copy` is a consuming identity, not fan-out. -/
inductive BGate where
  | pad
  | input (i : Nat)
  | const (b : Bool)
  | drop (p : Nat)
  | copy (p : Nat)
  | neg (p : Nat)
  | cmp (p q : Nat)
  deriving DecidableEq

def BGate.refs : BGate → List Nat
  | .input _ | .const _ | .pad => []
  | .drop p | .copy p | .neg p => [p]
  | .cmp p q => [p, q]

def BGate.isCmp : BGate → Bool
  | .cmp .. => true
  | _ => false

def BGate.eval (g : BGate) (x : Nat → Bool) (v : Nat → Option Bool) :
    Option (Option Bool × Option Bool) :=
  match g with
  | .pad => some (none, none)
  | .input i => some (some (x i), none)
  | .const b => some (some b, none)
  | .drop p => (v p).map fun _ => (none, none)
  | .copy p => (v p).map fun b => (some b, none)
  | .neg p => (v p).map fun b => (some (!b), none)
  | .cmp p q =>
    match v p, v q with
    | some b, some c => some (some (b && c), some (b || c))
    | _, _ => none

def bStep (x : Nat → Bool) (s : Store Bool) (g : BGate) : Option (Store Bool) :=
  s.commit g.refs (g.eval x s.out)

def bRun (x : Nat → Bool) (gs : List BGate) : Option (Store Bool) :=
  gs.foldlM (bStep x) Store.empty

theorem bRun_append (x : Nat → Bool) (gs hs : List BGate) :
    bRun x (gs ++ hs) = (bRun x gs).bind (fun s => hs.foldlM (bStep x) s) := by
  simp [bRun, List.foldlM_append]

theorem bRun_snoc (x : Nat → Bool) (gs : List BGate) (g : BGate) :
    bRun x (gs ++ [g]) = (bRun x gs).bind (fun s => bStep x s g) := by
  simp [bRun_append]

theorem bRun_history {x gs hs s t p} (h : bRun x gs = some s)
    (k : bRun x (gs ++ hs) = some t) (hp : p < 2 * s.time) : t.out p = s.out p := by
  rw [bRun_append, h] at k
  exact Store.fold_history BGate.refs (fun g => g.eval x) (gs := hs) k hp

end CCV.Model
