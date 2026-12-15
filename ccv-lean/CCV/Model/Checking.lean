import CCV.Model.CheckingStep

namespace CCV.Model

variable {N : Nat}

def check (gs : List (Gate N)) : Option (Store Kind) :=
  gs.foldlM checkStep Store.empty

def reject (gs : List (Gate N)) : Bool := (check gs).isNone

/-- Unchecked propagation is total, so every syntactic prefix has a shape. -/
def kindsOf (gs : List (Gate N)) : Store Kind := gs.foldl extendKinds Store.empty

def WellTypedFrom (s : Store Kind) (gs : List (Gate N)) : Prop :=
  ∀ pre g post, gs = pre ++ g :: post → ValidAt (pre.foldl extendKinds s) g

def WellTyped (gs : List (Gate N)) : Prop := WellTypedFrom Store.empty gs

theorem wellTypedFrom_cons (s : Store Kind) (g : Gate N) (gs : List (Gate N)) :
    WellTypedFrom s (g :: gs) ↔ ValidAt s g ∧ WellTypedFrom (extendKinds s g) gs := by
  constructor
  · intro h
    refine ⟨h [] g gs rfl, fun pre k post he => h (g :: pre) k post ?_⟩
    exact congrArg (List.cons g) he
  · rintro ⟨hg, hgs⟩ (_ | ⟨k, pre⟩) a post he
    · obtain ⟨rfl, _⟩ := List.cons.inj he
      exact hg
    · obtain ⟨rfl, h⟩ := List.cons.inj he
      exact hgs pre a post h

theorem wellTypedFrom_nil (s : Store Kind) : WellTypedFrom s ([] : List (Gate N)) := by
  intro pre g post he
  cases pre <;> cases he

private theorem checkFrom_cases (gs : List (Gate N)) (s : Store Kind) :
    (gs.foldlM checkStep s = some (gs.foldl extendKinds s) ∧ WellTypedFrom s gs) ∨
    (gs.foldlM checkStep s = none ∧ ∃ pre g post, gs = pre ++ g :: post ∧
      WellTypedFrom s pre ∧ BadAt (pre.foldl extendKinds s) g) := by
  induction gs generalizing s with
  | nil => exact .inl ⟨rfl, wellTypedFrom_nil s⟩
  | cons g gs ih =>
    by_cases hg : ValidAt s g
    · rw [List.foldlM_cons, show checkStep s g = some (extendKinds s g) by simp [checkStep, hg]]
      rcases ih (extendKinds s g) with ⟨h, hw⟩ | ⟨h, pre, k, post, he, hw, hb⟩
      · exact .inl ⟨h, (wellTypedFrom_cons ..).mpr ⟨hg, hw⟩⟩
      · exact .inr ⟨h, g :: pre, k, post, congrArg (List.cons g) he,
          (wellTypedFrom_cons ..).mpr ⟨hg, hw⟩, hb⟩
    · rw [List.foldlM_cons, (checkStep_none_iff s g).mpr hg]
      exact .inr ⟨rfl, [], g, gs, rfl, wellTypedFrom_nil s, hg⟩

theorem check_some_iff (gs : List (Gate N)) (t : Store Kind) :
    check gs = some t ↔ WellTyped gs ∧ kindsOf gs = t := by
  rcases checkFrom_cases gs Store.empty with ⟨h, hw⟩ | ⟨h, pre, g, post, he, _, hb⟩
  · simp only [check, h, Option.some.injEq, WellTyped, hw, true_and, kindsOf]
  · exact iff_of_false (by simp [check, h]) (fun ⟨hw, _⟩ => hb (hw pre g post he))

/-- An illegal description has a first bad record following a legal prefix. -/
theorem check_none_iff_badAt (gs : List (Gate N)) : check gs = none ↔
    ∃ pre g post, gs = pre ++ g :: post ∧ WellTyped pre ∧ BadAt (kindsOf pre) g := by
  rcases checkFrom_cases gs Store.empty with ⟨h, hw⟩ | ⟨h, hb⟩
  · refine iff_of_false (by simp [check, h]) ?_
    rintro ⟨pre, g, post, he, _, hb⟩
    exact hb (hw pre g post he)
  · exact iff_of_true h hb

theorem wellTyped_iff_check (gs : List (Gate N)) : WellTyped gs ↔ (check gs).isSome := by
  rw [Option.isSome_iff_exists]
  exact ⟨fun h => ⟨_, (check_some_iff gs _).mpr ⟨h, rfl⟩⟩,
    fun ⟨_, h⟩ => ((check_some_iff gs _).mp h).1⟩

instance (gs : List (Gate N)) : Decidable (WellTyped gs) :=
  decidable_of_iff _ (wellTyped_iff_check gs).symm

theorem reject_iff (gs : List (Gate N)) : reject gs = true ↔ ¬ WellTyped gs := by
  rw [wellTyped_iff_check]
  unfold reject
  cases check gs <;> simp

theorem BadAt.reject {pre post : List (Gate N)} {g : Gate N} (h : BadAt (kindsOf pre) g) :
    reject (pre ++ g :: post) = true :=
  (reject_iff _).mpr (fun hw => h (hw pre g post rfl))

theorem foldlM_check_eq_map (x : Nat → Bool) (gs : List (Gate N)) (s : Store (Val N)) :
    gs.foldlM checkStep s.kinds = (gs.foldlM (step x) s).map Store.kinds := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldlM_cons, List.foldlM_cons, checkStep_eq_map_step x]
    cases step x s g with
    | none => rfl
    | some t => exact ih t

/-- Erasure of any execution is exactly the static archive, also on rejection. -/
theorem check_eq_map_run (x : Nat → Bool) (gs : List (Gate N)) :
    check gs = (run x gs).map Store.kinds := foldlM_check_eq_map x gs Store.empty

theorem wellTyped_iff_run (x : Nat → Bool) (gs : List (Gate N)) :
    WellTyped gs ↔ ∃ s, run x gs = some s := by
  rw [wellTyped_iff_check, check_eq_map_run x, Option.isSome_map, Option.isSome_iff_exists]

theorem check_none_iff (x : Nat → Bool) (gs : List (Gate N)) :
    check gs = none ↔ run x gs = none := by
  rw [check_eq_map_run x, Option.map_eq_none_iff]

theorem reject_iff_run_none (x : Nat → Bool) (gs : List (Gate N)) :
    reject gs = true ↔ run x gs = none := by
  rw [← check_none_iff x, reject, Option.isNone_iff_eq_none]

theorem BadAt.run_none {pre post : List (Gate N)} {g : Gate N} (h : BadAt (kindsOf pre) g)
    (x : Nat → Bool) : run x (pre ++ g :: post) = none :=
  (reject_iff_run_none x _).mp h.reject

theorem run_none_iff_run_none (x y : Nat → Bool) (gs : List (Gate N)) :
    run x gs = none ↔ run y gs = none := by
  rw [← check_none_iff x, check_none_iff y]

theorem run_kinds_independent (x y : Nat → Bool) (gs : List (Gate N)) :
    (run x gs).map Store.kinds = (run y gs).map Store.kinds := by
  rw [← check_eq_map_run x, check_eq_map_run y]

theorem run_success_independent {x : Nat → Bool} {gs : List (Gate N)} {s : Store (Val N)}
    (h : run x gs = some s) (y : Nat → Bool) :
    ∃ t, run y gs = some t ∧ t.kinds = s.kinds := by
  apply Option.map_eq_some_iff.mp
  rw [run_kinds_independent y x, h]
  rfl

#print axioms check_some_iff
#print axioms check_none_iff_badAt
#print axioms reject_iff
#print axioms check_eq_map_run
#print axioms wellTyped_iff_run
#print axioms reject_iff_run_none
#print axioms run_kinds_independent
#print axioms run_success_independent

-- Repeated external loads are distinct ports. Splitting need not use a packing label.
example : WellTyped (N := 3) [.input 5, .input 5, .pack 0 1 0 2, .perm id 4,
    .split 2 6, .cmp 8 9, .drop 10, .copy 11] := by decide

example : reject (N := 3) [.const true, .const false, .pack 1 1 0 2] = true := by decide
example : reject (N := 3) [.load .top, .perm (fun _ => 0) 0] = true := by decide
example : reject (N := 3) [.input 5, .cmp 0 0] = true := by decide
example : reject (N := 3) [.input 5, .copy 0, .neg 0] = true := by decide
example : reject (N := 3) [.input 5, .drop 1] = true := by decide
example : reject (N := 3) [.copy 2, .input 5] = true := by decide
example : reject (N := 3) [.input 5, .load .bot, .meetJoin 2 0] = true := by decide

end CCV.Model
