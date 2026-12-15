import CCV.Model.Core

namespace CCV.Model

variable {N : Nat}

/-- Translation is one record for one record, including padding and discards. -/
def BGate.embed (N : Nat) : BGate → Gate N
  | .pad => .pad
  | .input i => .input i
  | .const b => .const b
  | .drop p => .drop p
  | .copy p => .copy p
  | .neg p => .neg p
  | .cmp p q => .cmp p q

@[simp] theorem BGate.refs_embed (N : Nat) (g : BGate) : (g.embed N).refs = g.refs := by
  cases g <;> rfl

@[simp] theorem BGate.isCmp_embed (N : Nat) (g : BGate) : (g.embed N).isCmp = g.isCmp := by
  cases g <;> rfl

@[simp] theorem flatMap_refs_embed (N : Nat) (gs : List BGate) :
    (gs.map (BGate.embed N)).flatMap Gate.refs = gs.flatMap BGate.refs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons, List.flatMap_cons, BGate.refs_embed, ih]

@[simp] theorem countP_embed (N : Nat) (gs : List BGate) :
    (gs.map (BGate.embed N)).countP Gate.isCmp = gs.countP BGate.isCmp := by
  rw [List.countP_map, show Gate.isCmp ∘ BGate.embed N = BGate.isCmp from
    funext (BGate.isCmp_embed N)]

def embedSlots (N : Nat) (ys : Option Bool × Option Bool) : Option (Val N) × Option (Val N) :=
  (ys.1.map Val.bit, ys.2.map Val.bit)

theorem BGate.eval_embed (N : Nat) (g : BGate) (x : Nat → Bool) (v : Nat → Option Bool) :
    (g.embed N).eval x (fun p => (v p).map Val.bit) = (g.eval x v).map (embedSlots N) := by
  cases g with
  | pad | input _ | const _ => rfl
  | drop p | copy p | neg p =>
    simp only [embed, Gate.eval, eval]
    cases v p <;> rfl
  | cmp p q =>
    simp only [embed, Gate.eval, eval]
    cases v p <;> cases v q <;> rfl

namespace Store

def embed (N : Nat) (s : Store Bool) : Store (Val N) where
  time := s.time
  out p := (s.out p).map Val.bit
  used := s.used

@[simp] theorem embed_time (N : Nat) (s : Store Bool) : (s.embed N).time = s.time := rfl

@[simp] theorem embed_out (N : Nat) (s : Store Bool) (p : Nat) :
    (s.embed N).out p = (s.out p).map Val.bit := rfl

@[simp] theorem embed_used (N : Nat) (s : Store Bool) : (s.embed N).used = s.used := rfl

@[simp] theorem embed_inj {s t : Store Bool} : embed N s = embed N t ↔ s = t := by
  cases s; cases t
  simp only [embed, mk.injEq]
  constructor
  · rintro ⟨rfl, h, rfl⟩
    refine ⟨rfl, ?_, rfl⟩
    funext p
    exact (Option.map_inj_right (f := @Val.bit N) fun _ _ => Val.bit.inj).mp (congrFun h p)
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl⟩

theorem push_embed (N : Nat) (s : Store Bool) (ps ys) :
    (s.embed N).push ps (embedSlots N ys) = embed N (s.push ps ys) := by
  simp only [push, embed, mk.injEq, true_and, and_true]
  funext p
  rw [apply_ite (f := Option.map (@Val.bit N)), apply_ite (f := Option.map (@Val.bit N))]
  rfl

theorem commit_embed (N : Nat) (s : Store Bool) (ps ys) :
    (s.embed N).commit ps (ys.map (embedSlots N)) = (s.commit ps ys).map (embed N) := by
  unfold commit
  rw [apply_ite (f := Option.map (embed N))]
  congr 1
  cases ys with
  | none => rfl
  | some z => exact congrArg some (push_embed N s ps z)

end Store

theorem step_embed (N : Nat) (x : Nat → Bool) (s : Store Bool) (g : BGate) :
    step x (s.embed N) (g.embed N) = (bStep x s g).map (Store.embed N) := by
  unfold step bStep
  rw [BGate.refs_embed, show (s.embed N).out = (fun p => (s.out p).map Val.bit) from rfl,
    BGate.eval_embed, Store.commit_embed]

theorem foldlM_embed (N : Nat) (x : Nat → Bool) (gs : List BGate) (s : Store Bool) :
    (gs.map (BGate.embed N)).foldlM (step x) (s.embed N) =
      (gs.foldlM (bStep x) s).map (Store.embed N) := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons, List.foldlM_cons, List.foldlM_cons, step_embed]
    cases bStep x s g with
    | none => rfl
    | some u => exact ih u

/-- No validity premise: a missing argument and a failed consumption check both propagate. -/
theorem run_embed (N : Nat) (x : Nat → Bool) (gs : List BGate) :
    run x (gs.map (BGate.embed N)) = (bRun x gs).map (Store.embed N) :=
  foldlM_embed N x gs Store.empty

theorem run_embed_eq_some_iff (x : Nat → Bool) (gs : List BGate) (t : Store (Val N)) :
    run x (gs.map (BGate.embed N)) = some t ↔
      ∃ s, bRun x gs = some s ∧ Store.embed N s = t := by
  rw [run_embed, Option.map_eq_some_iff]

theorem run_embed_some_iff (N : Nat) (x : Nat → Bool) (gs : List BGate) (s : Store Bool) :
    run x (gs.map (BGate.embed N)) = some (Store.embed N s) ↔ bRun x gs = some s := by
  rw [run_embed]
  exact Option.map_inj_right (f := Store.embed N) (o' := some s) fun _ _ => Store.embed_inj.mp

theorem run_embed_none_iff (N : Nat) (x : Nat → Bool) (gs : List BGate) :
    run x (gs.map (BGate.embed N)) = none ↔ bRun x gs = none := by
  rw [run_embed, Option.map_eq_none_iff]

/-- The outer option records rejection, the inner one an unoccupied port. -/
theorem run_embed_out (N : Nat) (x : Nat → Bool) (gs : List BGate) (p : Nat) :
    (run x (gs.map (BGate.embed N))).map (fun t => t.out p) =
      (bRun x gs).map (fun s => (s.out p).map (@Val.bit N)) := by
  rw [run_embed, Option.map_map]
  rfl

theorem run_embed_observe_iff (N : Nat) (x : Nat → Bool) (gs : List BGate) (p : Nat) (b : Bool) :
    (run x (gs.map (BGate.embed N))).bind (fun t => t.out p) = some (.bit b) ↔
      (bRun x gs).bind (fun s => s.out p) = some b := by
  rw [run_embed]
  cases bRun x gs <;> simp [Option.map_eq_some_iff]

theorem run_embed_used (N : Nat) (x : Nat → Bool) (gs : List BGate) :
    (run x (gs.map (BGate.embed N))).map Store.used = (bRun x gs).map Store.used := by
  rw [run_embed, Option.map_map]
  rfl

/-- Partial inverse on syntax. This does not inspect the assignment or test validity. -/
def Gate.toBGate? : Gate N → Option BGate
  | .pad => some .pad
  | .input i => some (.input i)
  | .const b => some (.const b)
  | .drop p => some (.drop p)
  | .copy p => some (.copy p)
  | .neg p => some (.neg p)
  | .cmp p q => some (.cmp p q)
  | _ => none

def Gate.isBoolean (g : Gate N) : Bool := g.toBGate?.isSome

theorem Gate.toBGate?_eq_some_iff {g : Gate N} {b : BGate} :
    g.toBGate? = some b ↔ g = b.embed N := by
  constructor
  · intro h
    cases g <;> simp [toBGate?] at h <;> subst b <;> rfl
  · rintro rfl
    cases b <;> rfl

theorem mapM_toBGate?_eq_some_iff (gs : List (Gate N)) (bs : List BGate) :
    gs.mapM Gate.toBGate? = some bs ↔ gs = bs.map (BGate.embed N) := by
  induction gs generalizing bs with
  | nil => cases bs <;> simp
  | cons g gs ih =>
    cases bs <;> simp [List.mapM_cons, Option.bind_eq_some_iff, Gate.toBGate?_eq_some_iff, ih]

@[simp] theorem mapM_toBGate?_embed (N : Nat) (bs : List BGate) :
    (bs.map (BGate.embed N)).mapM Gate.toBGate? = some bs :=
  (mapM_toBGate?_eq_some_iff _ _).mpr rfl

@[simp] theorem map_embed_inj {bs cs : List BGate} :
    bs.map (BGate.embed N) = cs.map (BGate.embed N) ↔ bs = cs := by
  rw [← mapM_toBGate?_eq_some_iff, mapM_toBGate?_embed, Option.some.injEq]

theorem all_isBoolean_iff (gs : List (Gate N)) :
    gs.all Gate.isBoolean = true ↔ ∃ bs : List BGate, gs = bs.map (BGate.embed N) := by
  have test : (gs.mapM Gate.toBGate?).isSome = gs.all Gate.isBoolean := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      rw [List.mapM_cons, List.all_cons, ← ih, Gate.isBoolean]
      cases g.toBGate? <;> cases gs.mapM Gate.toBGate? <;> rfl
  rw [← test, Option.isSome_iff_exists]
  exact exists_congr (mapM_toBGate?_eq_some_iff gs)

/- The first successful plane-specific gate on a Boolean archive must be a load
   or a pack. Both leave a plane in the left slot, even if it is later consumed. -/
private theorem first_plane {x : Nat → Bool} {s : Store Bool} {g : Gate N} {t : Store (Val N)}
    (hg : g.toBGate? = none) (h : step x (s.embed N) g = some t) :
    ∃ u, t.out (2 * s.time) = some (.plane u) ∧ 2 * s.time < 2 * t.time := by
  obtain ⟨ys, he, rfl⟩ := (Store.commit_some_iff.mp h).2.2
  have left : ∃ u, ys.1 = some (.plane u) := by
    cases g <;> simp [Gate.toBGate?] at hg
    case load u => cases he; exact ⟨u, rfl⟩
    case dual p => cases hp : s.out p <;> simp [Gate.eval, hp] at he
    case perm f p => cases hp : s.out p <;> simp [Gate.eval, hp] at he
    case meetJoin p q =>
      cases hp : s.out p <;> cases hq : s.out q <;> simp [Gate.eval, hp, hq] at he
    case pack i j p q =>
      simp only [Gate.eval, Store.embed_out] at he
      split at he
      · cases hp : s.out p <;> cases hq : s.out q <;> simp [hp, hq] at he
        subst ys
        exact ⟨_, rfl⟩
      · contradiction
    case split i p => cases hp : s.out p <;> simp [Gate.eval, hp] at he
  obtain ⟨u, hu⟩ := left
  exact ⟨u, (Store.push_left (s.embed N) _ ys).trans hu,
    Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self s.time) (by decide)⟩

private theorem plane_of_fold {x : Nat → Bool} {gs : List (Gate N)} {s : Store Bool}
    {t : Store (Val N)} (h : gs.foldlM (step x) (s.embed N) = some t)
    (hn : gs.all Gate.isBoolean = false) : ∃ p u, t.out p = some (.plane u) := by
  induction gs generalizing s with
  | nil => contradiction
  | cons g gs ih =>
    rw [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, ht⟩ := h
    cases hg : g.toBGate? with
    | none =>
      obtain ⟨u, hu, hp⟩ := first_plane hg hv
      have old := Store.fold_history Gate.refs (fun g => g.eval x) (gs := gs) ht hp
      exact ⟨_, u, old.trans hu⟩
    | some b =>
      rw [Gate.toBGate?_eq_some_iff.mp hg, step_embed, Option.map_eq_some_iff] at hv
      obtain ⟨s', _, rfl⟩ := hv
      have hb : g.isBoolean = true := by rw [Gate.isBoolean, hg]; rfl
      rw [List.all_cons, hb, Bool.true_and] at hn
      exact ih ht hn

theorem run_has_plane_iff {x : Nat → Bool} {gs : List (Gate N)} {t : Store (Val N)}
    (h : run x gs = some t) :
    (∃ p u, t.out p = some (.plane u)) ↔ gs.all Gate.isBoolean = false := by
  constructor
  · rintro ⟨p, u, hp⟩
    cases hg : gs.all Gate.isBoolean with
    | false => rfl
    | true =>
      obtain ⟨bs, rfl⟩ := (all_isBoolean_iff gs).mp hg
      obtain ⟨s, _, rfl⟩ := (run_embed_eq_some_iff x bs t).mp h
      simp [Option.map_eq_some_iff] at hp
  · exact plane_of_fold (gs := gs) (s := Store.empty) (x := x) h

theorem all_isBoolean_iff_no_plane {x : Nat → Bool} {gs : List (Gate N)} {t : Store (Val N)}
    (h : run x gs = some t) :
    gs.all Gate.isBoolean = true ↔ ∀ p u, t.out p ≠ some (.plane u) := by
  rw [← Bool.not_eq_false, ← run_has_plane_iff h]
  exact ⟨fun hn p u hp => hn ⟨p, u, hp⟩, fun hn ⟨p, u, hp⟩ => hn p u hp⟩

/-- Exact reflection for *arbitrary* mixed syntax, with no Boolean-subset premise. -/
theorem run_eq_embed_iff (x : Nat → Bool) (gs : List (Gate N)) (s : Store Bool) :
    run x gs = some (s.embed N) ↔ (gs.mapM Gate.toBGate?).bind (bRun x) = some s := by
  constructor
  · intro h
    have hg := (all_isBoolean_iff_no_plane h).mpr (by intro p u; simp [Option.map_eq_some_iff])
    obtain ⟨bs, rfl⟩ := (all_isBoolean_iff gs).mp hg
    rw [mapM_toBGate?_embed, Option.bind_some]
    exact (run_embed_some_iff N x bs s).mp h
  · intro h
    obtain ⟨bs, hg, hb⟩ := Option.bind_eq_some_iff.mp h
    rw [(mapM_toBGate?_eq_some_iff gs bs).mp hg, run_embed_some_iff]
    exact hb

/- Two loads of one external bit are independent. Both compared inputs and
   both outputs remain observable after a discard and a consuming copy. -/
example (x : Nat → Bool) (i N : Nat) :
    (run x (([.input i, .input i, .neg 2, .cmp 0 4, .drop 6, .copy 7] : List BGate).map
      (BGate.embed N))).map (fun t => (t.out 0, t.out 4, t.out 6, t.out 7, t.used)) =
    some (some (.bit (x i)), some (.bit (!(x i))), some (.bit false), some (.bit true),
      [2, 0, 4, 6, 7]) := by
  change some (some (@Val.bit N (x i)), some (@Val.bit N (!(x i))),
    some (@Val.bit N (x i && !(x i))), some (@Val.bit N (x i || !(x i))), [2, 0, 4, 6, 7]) = _
  cases x i <;> rfl

example (x : Nat → Bool) (i N : Nat) :
    run x (([.input i, .cmp 0 0] : List BGate).map (BGate.embed N)) = none := by
  rw [run_embed_none_iff]
  rfl

example (x : Nat → Bool) (i N : Nat) :
    run x (([.input i, .copy 0, .neg 0] : List BGate).map (BGate.embed N)) = none := by
  rw [run_embed_none_iff]
  rfl

example (x : Nat → Bool) (i N : Nat) :
    run x (([.input i, .drop 1] : List BGate).map (BGate.embed N)) = none := by
  rw [run_embed_none_iff]
  rfl

example (x : Nat → Bool) (i N : Nat) :
    run x (([.copy 2, .input i] : List BGate).map (BGate.embed N)) = none := by
  rw [run_embed_none_iff]
  rfl

example (x : Nat → Bool) (u : Plane N) :
    (run x [.load u, .drop 0]).map (fun t => (t.out 0, t.used)) = some (some (.plane u), [0]) :=
  rfl

#print axioms flatMap_refs_embed
#print axioms step_embed
#print axioms foldlM_embed
#print axioms run_embed
#print axioms run_embed_eq_some_iff
#print axioms run_embed_some_iff
#print axioms run_embed_none_iff
#print axioms run_embed_out
#print axioms run_embed_observe_iff
#print axioms run_embed_used
#print axioms countP_embed
#print axioms mapM_toBGate?_eq_some_iff
#print axioms map_embed_inj
#print axioms all_isBoolean_iff
#print axioms run_has_plane_iff
#print axioms all_isBoolean_iff_no_plane
#print axioms run_eq_embed_iff

end CCV.Model
