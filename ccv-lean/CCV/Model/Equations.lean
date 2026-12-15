import CCV.Model.Semantics

namespace CCV.Model

namespace Kernel

variable {γ α : Type} {K : Kernel γ α} {gs : List γ} {s : Store α}

/-- A simultaneous specification on port addresses. Unlike `exec`, this does not
run a state machine and has no auxiliary store or prefix witnesses. -/
structure Equations (K : Kernel γ α) (gs : List γ) (v : Nat → Option α) : Prop where
  linear : (gs.flatMap K.refs).Nodup
  outside : ∀ p, 2 * gs.length ≤ p → v p = none
  record : ∀ (pre : List γ) (g : γ) (post : List γ), gs = pre ++ g :: post →
    (∀ p ∈ K.refs g, p < 2 * pre.length) ∧
    K.eval g v = some (v (2 * pre.length), v (2 * pre.length + 1))

theorem Trace.equations (h : K.Trace gs s) : K.Equations gs s.out := by
  refine ⟨h.linear, ?_, ?_⟩
  · intro p hp
    cases hx : s.out p with
    | none => rfl
    | some a =>
      rw [← h.time] at hp
      exact False.elim (Nat.not_lt_of_ge hp (h.valid.bound p a hx))
  · rintro pre g post rfl
    exact h.equation

theorem Equations.reconstruct {v : Nat → Option α} (h : K.Equations gs v) :
    ∃ s, K.Trace gs s ∧ s.out = v := by
  suffices ∀ (post pre : List γ) (t : Store α), gs = pre ++ post → K.Trace pre t →
      (∀ p < 2 * pre.length, t.out p = v p) → ∃ s, K.Trace gs s ∧ s.out = v by
    exact this gs [] Store.empty (by simp) .empty (by simp)
  intro post
  induction post with
  | nil =>
    intro pre t he ht ho
    rw [List.append_nil] at he
    subst pre
    refine ⟨t, ht, funext fun p => ?_⟩
    by_cases hp : p < 2 * gs.length
    · exact ho p hp
    · exact (ht.equations.outside p (Nat.le_of_not_lt hp)).trans
        (h.outside p (Nat.le_of_not_lt hp)).symm
  | cons g post ih =>
    intro pre t he ht ho
    obtain ⟨earlier, result⟩ := h.record pre g post he
    have eq := (K.locality g t.out v (fun p hp => ho p (earlier p hp))).trans result
    have hn := h.linear
    rw [he, List.flatMap_append, List.flatMap_cons, ← List.append_assoc, ← ht.used] at hn
    obtain ⟨_, hd, dis⟩ := List.pairwise_append.mp (List.pairwise_append.mp hn).1
    let z := (v (2 * pre.length), v (2 * pre.length + 1))
    have e : K.Event t g z := ⟨ht.valid, hd, fun p hp =>
      ⟨K.reads g t.out z eq p hp, fun hu => dis p hu p hp rfl⟩, eq⟩
    refine ih (pre ++ [g]) _ (by simpa using he) (.snoc ht e) ?_
    intro p hp
    simp only [List.length_append, List.length_singleton] at hp
    simp only [Store.push, ht.time, z]
    split
    · subst p; rfl
    · split
      · subst p; rfl
      · exact ho p (by omega)

theorem exec_iff_equations : K.exec gs = some s ↔
    s.time = gs.length ∧ s.used = gs.flatMap K.refs ∧ K.Equations gs s.out := by
  constructor
  · intro h
    have t := trace_of_exec h
    exact ⟨t.time, t.used, t.equations⟩
  · rintro ⟨ht, hu, he⟩
    obtain ⟨t, hh, ho⟩ := he.reconstruct
    have htime := hh.time.trans ht.symm
    have hused := hh.used.trans hu.symm
    have eq : t = s := by
      cases t; cases s; simp_all only
    exact eq ▸ hh.exec

theorem Equations.unique {v w : Nat → Option α} (hv : K.Equations gs v)
    (hw : K.Equations gs w) : v = w := by
  obtain ⟨s, hs, rfl⟩ := hv.reconstruct
  obtain ⟨t, ht, rfl⟩ := hw.reconstruct
  exact congrArg Store.out (Option.some.inj (hs.exec.symm.trans ht.exec))

#print axioms exec_iff_equations
#print axioms Equations.unique

end Kernel

theorem bRun_iff_equations {x gs s} : bRun x gs = some s ↔
    s.time = gs.length ∧ s.used = gs.flatMap BGate.refs ∧ (boolean x).Equations gs s.out :=
  Kernel.exec_iff_equations (K := boolean x)

theorem run_iff_equations {N : Nat} {x} {gs : List (Gate N)} {s} : run x gs = some s ↔
    s.time = gs.length ∧ s.used = gs.flatMap Gate.refs ∧ (mixed N x).Equations gs s.out :=
  Kernel.exec_iff_equations (K := mixed N x)

#print axioms bRun_iff_equations
#print axioms run_iff_equations

end CCV.Model
