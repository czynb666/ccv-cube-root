import CCV.HistoryVerifier.ClockMachine

namespace CCV.HistoryVerifier.Clock
open CCV.Replay

variable {g : Gen} {params addr : List Bool} {U : Nat} {s t : State g}

/-- Uncharged lists denote only the two original inputs or head positions.
    Free cells plus occupied generator cells stay equal to `U`, including
    while borrowing and restoring the clock. -/
def Invariant (params addr : List Bool) (U : Nat) : State g → Prop
  | .tally p a rest r _ | .carry p a rest r _ _ | .reset p a rest r _ _ =>
    p = params ∧ a = addr ∧ rest ∈ Cover.suffixes params ∧ r.length = U
  | .seed p a l r _ _ => p = params ∧ a = addr ∧ l.length + r.length = U
  | .feed p src rev r _ => p = params ∧ addr = rev.reverse ++ src ∧ rev.length + r.length = U
  | .load p rev a r _ => p = params ∧ addr = rev.reverse ++ a ∧ rev.length + a.length + r.length = U
  | .test c r _ | .borrow c r _ _ | .put c r _ _ =>
    g.ReadOnly params none c ∧ g.cost c + r.length = U
  | .done _ => True

theorem invariant_initial (g : Gen) (params addr : List Bool) (U : Nat) :
    Invariant params addr U (initial g params addr U) :=
  ⟨rfl, rfl, Cover.mem_suffixes _, List.length_replicate⟩

theorem Invariant.next (h : Invariant params addr U s) (hs : step g s = some t) :
    Invariant params addr U t := by
  cases s with
  | tally p a rest r x =>
    cases rest with
    | nil => cases Option.some.inj hs; exact ⟨h.1, h.2.1, h.2.2.2⟩
    | cons v rest =>
      cases Option.some.inj hs
      exact ⟨h.1, h.2.1, Cover.tail_mem h.2.2.1, h.2.2.2⟩
  | carry p a rest r x y =>
    cases x with
    | nil => cases Option.some.inj hs; exact h
    | cons v _ => cases v <;> cases Option.some.inj hs <;> exact h
  | reset p a rest r x y => cases y <;> cases Option.some.inj hs <;> exact h
  | seed p a l r x y =>
    cases l with
    | nil =>
      cases x with
      | nil => cases Option.some.inj hs; exact ⟨h.1, h.2.1.symm, h.2.2⟩
      | cons => cases Option.some.inj hs; exact h
    | cons _ l =>
      cases Option.some.inj hs
      refine ⟨h.1, h.2.1, ?_⟩
      simpa only [List.length_cons, Nat.succ_add, Nat.add_succ] using h.2.2
  | feed p src rev r x =>
    cases src with
    | nil => cases Option.some.inj hs; exact ⟨h.1, h.2.1, h.2.2⟩
    | cons v src =>
      cases r with
      | nil => cases Option.some.inj hs; exact True.intro
      | cons _ r =>
        cases Option.some.inj hs
        refine ⟨h.1, ?_, ?_⟩
        · simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using h.2.1
        · simpa only [List.length_cons, Nat.succ_add, Nat.add_succ] using h.2.2
  | load p rev a r x =>
    cases rev with
    | nil =>
      cases Option.some.inj hs
      rw [h.1]
      exact ⟨g.readOnly_start _ _ _, by simpa using h.2.2⟩
    | cons v rev =>
      cases Option.some.inj hs
      refine ⟨h.1, ?_, ?_⟩
      · simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using h.2.1
      · simpa only [List.length_cons, Nat.succ_add, Nat.add_succ] using h.2.2
  | test c r x =>
    cases c with
    | stopped => cases Option.some.inj hs; exact True.intro
    | active => cases Option.some.inj hs; exact h
  | borrow c r x y =>
    cases x with
    | nil => cases Option.some.inj hs; exact True.intro
    | cons v _ => cases v <;> cases Option.some.inj hs <;> exact h
  | put c r x y =>
    cases y with
    | cons => cases Option.some.inj hs; exact h
    | nil =>
      cases e : g.step c with
      | none => simp [step, e] at hs; subst t; exact True.intro
      | some d =>
        have ha := adjust_spec e h.2
        cases hr : adjust g c r with
        | none => simp [step, e, hr] at hs; subst t; exact True.intro
        | some z =>
          simp [step, e, hr] at hs
          subst t
          rw [hr] at ha
          exact ⟨h.1.next e, ha⟩
  | done => cases hs

theorem Invariant.run {B : Nat} (hs : Invariant params addr U s)
    (r : Run (step g) (cost g) B s t) : Invariant params addr U t := by
  induction r with
  | refl => exact hs
  | cons h _ _ ih => exact ih (hs.next h)

theorem invariant_iter {n : Nat} (h : Run.iter (step g) (initial g params addr U) n = some t) :
    Invariant params addr U t :=
  (invariant_initial g params addr U).run (Run.of_iter h (Nat.le_refl _))

#print axioms Invariant.next
#print axioms invariant_iter

end CCV.HistoryVerifier.Clock
