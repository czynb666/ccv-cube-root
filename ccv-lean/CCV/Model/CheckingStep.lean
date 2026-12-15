import CCV.Model.Core
import CCV.Model.CheckingTable

namespace CCV.Model

variable {N : Nat}

inductive Kind where
  | bit
  | plane
  deriving DecidableEq

def Val.kind : Val N → Kind
  | .bit _ => .bit
  | .plane _ => .plane

def Store.kinds (s : Store (Val N)) : Store Kind where
  time := s.time
  out p := (s.out p).map Val.kind
  used := s.used

namespace Gate

/-- For `drop` and `copy` either type is allowed, but a port is still required. -/
def expected : Gate N → Option Kind
  | .neg _ | .cmp .. | .pack .. => some .bit
  | .dual _ | .perm .. | .meetJoin .. | .split .. => some .plane
  | .pad | .input _ | .const _ | .load _ | .drop _ | .copy _ => none

def paramsOK : Gate N → Prop
  | .pack i j _ _ => i ≠ j
  | .perm f _ => AtomPermutation f
  | _ => True

instance (g : Gate N) : Decidable g.paramsOK := by
  cases g <;> simp only [paramsOK] <;> infer_instance

def inputsOK (g : Gate N) (v : Nat → Option Kind) : Prop :=
  ∀ p ∈ g.refs, (v p).isSome ∧ (g.expected = none ∨ v p = g.expected)

instance (g : Gate N) (v : Nat → Option Kind) : Decidable (g.inputsOK v) := by
  unfold inputsOK
  infer_instance

/-- Slot types can be propagated even across malformed records. -/
def outputs (g : Gate N) (v : Nat → Option Kind) : Option Kind × Option Kind :=
  match g with
  | .pad | .drop _ => (none, none)
  | .copy p => (v p, none)
  | .input _ | .const _ | .neg _ => (some .bit, none)
  | .load _ | .dual _ | .perm .. | .pack .. => (some .plane, none)
  | .cmp .. | .split .. => (some .bit, some .bit)
  | .meetJoin .. => (some .plane, some .plane)

def infer (g : Gate N) (v : Nat → Option Kind) : Option (Option Kind × Option Kind) :=
  if g.paramsOK ∧ g.inputsOK v then some (g.outputs v) else none

theorem infer_eq_map_eval (g : Gate N) (x : Nat → Bool) (v : Nat → Option (Val N)) :
    g.infer (fun p => (v p).map Val.kind) =
      (g.eval x v).map (fun ys => (ys.1.map Val.kind, ys.2.map Val.kind)) := by
  cases g
  case' drop p | copy p | neg p | dual p | split _ p =>
    rcases hp : v p with _ | (b | u)
  case' perm f p =>
    by_cases ht : AtomPermutation f <;> rcases hp : v p with _ | (b | u)
  case' cmp p q | meetJoin p q =>
    rcases hp : v p with _ | (b | u) <;> rcases hq : v q with _ | (c | w)
  case' pack i j p q =>
    by_cases hij : i = j <;> rcases hp : v p with _ | (b | u) <;>
      rcases hq : v q with _ | (c | w)
  all_goals simp [infer, paramsOK, inputsOK, expected, refs, outputs, eval, Val.kind,
    atomTable_nodup_iff, *]

end Gate

/-- Check both forms of reuse separately: within the record and across records. -/
def ValidAt (s : Store Kind) (g : Gate N) : Prop :=
  s.used.Nodup ∧ g.refs.Nodup ∧ (∀ p ∈ g.refs, p ∉ s.used ∧ p < 2 * s.time) ∧
    g.paramsOK ∧ g.inputsOK s.out

instance (s : Store Kind) (g : Gate N) : Decidable (ValidAt s g) := by
  unfold ValidAt
  infer_instance

def extendKinds (s : Store Kind) (g : Gate N) : Store Kind :=
  s.push g.refs (g.outputs s.out)

def checkStep (s : Store Kind) (g : Gate N) : Option (Store Kind) :=
  if ValidAt s g then some (extendKinds s g) else none

theorem validAt_iff (s : Store Kind) (g : Gate N) : ValidAt s g ↔
    ((s.used ++ g.refs).Nodup ∧ ∀ p ∈ g.refs, p < 2 * s.time) ∧
      (g.paramsOK ∧ g.inputsOK s.out) := by
  rw [List.nodup_append]
  constructor
  · rintro ⟨hs, hg, hp, h⟩
    exact ⟨⟨⟨hs, hg, fun a ha b hb eq => (hp b hb).1 (eq ▸ ha)⟩, fun p h => (hp p h).2⟩, h⟩
  · rintro ⟨⟨⟨hs, hg, disj⟩, earlier⟩, h⟩
    exact ⟨hs, hg, fun p hp => ⟨fun mem => disj p mem p hp rfl, earlier p hp⟩, h⟩

theorem checkStep_eq_commit (s : Store Kind) (g : Gate N) :
    checkStep s g = s.commit g.refs (g.infer s.out) := by
  unfold checkStep Store.commit Gate.infer extendKinds
  by_cases hd : (s.used ++ g.refs).Nodup ∧ ∀ p ∈ g.refs, p < 2 * s.time
  · by_cases ht : g.paramsOK ∧ g.inputsOK s.out <;> simp only [validAt_iff, hd, ht] <;> simp
  · simp [validAt_iff, hd]

theorem Store.push_kinds (s : Store (Val N)) (ps ys) :
    s.kinds.push ps (ys.1.map Val.kind, ys.2.map Val.kind) = (s.push ps ys).kinds := by
  simp only [kinds, push, mk.injEq, true_and, and_true]
  funext p
  by_cases hl : p = 2 * s.time
  · simp [hl]
  · by_cases hr : p = 2 * s.time + 1 <;> simp [hl, hr]

theorem checkStep_eq_map_step (x : Nat → Bool) (s : Store (Val N)) (g : Gate N) :
    checkStep s.kinds g = (step x s g).map Store.kinds := by
  rw [checkStep_eq_commit, show s.kinds.out = (fun p => (s.out p).map Val.kind) from rfl,
    Gate.infer_eq_map_eval g x]
  unfold step Store.commit
  change (if (s.used ++ g.refs).Nodup ∧ ∀ p ∈ g.refs, p < 2 * s.time then _ else _) = _
  split
  · cases g.eval x s.out <;> simp [Store.push_kinds]
  · rfl

abbrev BadAt (s : Store Kind) (g : Gate N) : Prop := ¬ ValidAt s g

theorem checkStep_none_iff (s : Store Kind) (g : Gate N) :
    checkStep s g = none ↔ BadAt s g := by
  simp [checkStep, BadAt]

theorem step_none_iff_badAt (x : Nat → Bool) (s : Store (Val N)) (g : Gate N) :
    step x s g = none ↔ BadAt s.kinds g := by
  rw [← checkStep_none_iff, checkStep_eq_map_step x, Option.map_eq_none_iff]

namespace BadAt

variable {s : Store Kind} {g : Gate N} {p q : Nat}

theorem pack_same (i : Fin N) : BadAt s (.pack i i p q) :=
  fun h => h.2.2.2.1 rfl

theorem non_permutation {f : Fin N → Fin N} (hf : ¬ AtomPermutation f) :
    BadAt s (.perm f p) := fun h => hf h.2.2.2.1

theorem collision {f : Fin N → Fin N} {i j : Fin N} (hne : i ≠ j) (he : f i = f j) :
    BadAt s (.perm f p) := non_permutation (fun h => hne (h.1 he))

theorem duplicate (hdup : ¬ g.refs.Nodup) : BadAt s g :=
  fun h => hdup h.2.1

theorem same_port (hdup : g.refs = [p, p]) : BadAt s g :=
  duplicate (by simp [hdup])

theorem reused (hp : p ∈ g.refs) (hu : p ∈ s.used) : BadAt s g :=
  fun h => (h.2.2.1 p hp).1 hu

theorem forward (hp : p ∈ g.refs) (hf : 2 * s.time ≤ p) : BadAt s g :=
  fun h => Nat.not_lt_of_ge hf (h.2.2.1 p hp).2

theorem missing (hp : p ∈ g.refs) (hm : s.out p = none) : BadAt s g := by
  intro h
  have := (h.2.2.2.2 p hp).1
  simp [hm] at this

theorem wrong_kind {k : Kind} (hp : p ∈ g.refs) (hk : g.expected = some k)
    (hw : s.out p ≠ some k) : BadAt s g := by
  intro h
  rcases (h.2.2.2.2 p hp).2 with hn | he
  · simp [hk] at hn
  · exact hw (he.trans hk)

end BadAt

#print axioms Gate.infer_eq_map_eval
#print axioms checkStep_eq_map_step
#print axioms step_none_iff_badAt

end CCV.Model
