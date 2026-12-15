import CCV.Model.Machine

namespace CCV.Model

variable {α γ : Type}

def Store.Live (s : Store α) (p : Nat) : Prop := (∃ a, s.out p = some a) ∧ p ∉ s.used

structure Store.Valid (s : Store α) : Prop where
  bound : ∀ p a, s.out p = some a → p < 2 * s.time
  usedOut : ∀ p ∈ s.used, ∃ a, s.out p = some a
  linear : s.used.Nodup

theorem Store.valid_empty : (Store.empty (α := α)).Valid := by
  constructor <;> simp [empty]

/-- Gate data for a fixed assignment. `reads` excludes success on missing ports;
`locality` makes the output independent of all unreferenced cells. -/
structure Kernel (γ α : Type) where
  refs : γ → List Nat
  eval : γ → (Nat → Option α) → Option (Option α × Option α)
  reads : ∀ g v z, eval g v = some z → ∀ p ∈ refs g, ∃ a, v p = some a
  locality : ∀ g v w, (∀ p ∈ refs g, v p = w p) → eval g v = eval g w

namespace Kernel

def advance (K : Kernel γ α) (s : Store α) (g : γ) : Option (Store α) :=
  s.commit (K.refs g) (K.eval g s.out)

def exec (K : Kernel γ α) (gs : List γ) : Option (Store α) :=
  gs.foldlM K.advance Store.empty

theorem exec_append (K : Kernel γ α) (gs hs : List γ) :
    K.exec (gs ++ hs) = (K.exec gs).bind (fun s => hs.foldlM K.advance s) := by
  simp [exec, List.foldlM_append]

theorem exec_snoc (K : Kernel γ α) (gs : List γ) (g : γ) :
    K.exec (gs ++ [g]) = (K.exec gs).bind (fun s => K.advance s g) := by
  simp [exec_append]

/-- One local, legal transition, with both the old live inputs and fresh outputs. -/
structure Event (K : Kernel γ α) (s : Store α) (g : γ) (z : Option α × Option α) : Prop where
  valid : s.Valid
  distinct : (K.refs g).Nodup
  live : ∀ p ∈ K.refs g, s.Live p
  result : K.eval g s.out = some z

variable {K : Kernel γ α} {s t : Store α} {g : γ} {z : Option α × Option α}
  {gs hs : List γ} {p : Nat}

theorem Event.earlier (e : K.Event s g z) (hp : p ∈ K.refs g) : p < 2 * s.time := by
  obtain ⟨a, ha⟩ := (e.live p hp).1
  exact e.valid.bound p a ha

theorem Event.nodup (e : K.Event s g z) : (s.used ++ K.refs g).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨e.valid.linear, e.distinct, ?_⟩
  intro a ha b hb he
  exact (e.live b hb).2 (he ▸ ha)

theorem Event.advance (e : K.Event s g z) : K.advance s g = some (s.push (K.refs g) z) :=
  Store.commit_some_iff.mpr ⟨e.nodup, fun _ => e.earlier, z, e.result, rfl⟩

theorem event_of_advance (hv : s.Valid) (h : K.advance s g = some t) :
    ∃ z, K.Event s g z ∧ t = s.push (K.refs g) z := by
  obtain ⟨hn, _, z, hz, ht⟩ := Store.commit_some_iff.mp h
  obtain ⟨_, hd, dis⟩ := List.pairwise_append.mp hn
  refine ⟨z, ⟨hv, hd, ?_, hz⟩, ht⟩
  intro p hp
  exact ⟨K.reads g s.out z hz p hp, fun h' => dis p h' p hp rfl⟩

theorem Event.after (e : K.Event s g z) : (s.push (K.refs g) z).Valid := by
  refine ⟨?_, ?_, e.nodup⟩
  · intro p a ha
    rw [Store.push_time]
    by_cases h : p < 2 * (s.time + 1)
    · exact h
    have ho : s.out p = some a := by
      simpa [Store.push, show p ≠ 2 * s.time by omega, show p ≠ 2 * s.time + 1 by omega] using ha
    have := e.valid.bound p a ho
    omega
  · intro p hp
    have ho : ∃ a, s.out p = some a := by
      rcases List.mem_append.mp hp with hu | hr
      · exact e.valid.usedOut p hu
      · exact (e.live p hr).1
    obtain ⟨a, ha⟩ := ho
    exact ⟨a, (s.push_old _ _ (e.valid.bound p a ha)).trans ha⟩

theorem Event.live_old (_e : K.Event s g z) (hp : p < 2 * s.time) :
    (s.push (K.refs g) z).Live p ↔ s.Live p ∧ p ∉ K.refs g := by
  simp only [Store.Live, s.push_old _ _ hp, Store.push_used, List.mem_append, not_or,
    and_assoc]

theorem Event.live_fresh (e : K.Event s g z) (hp : 2 * s.time ≤ p) :
    (s.push (K.refs g) z).Live p ↔ ∃ a, (s.push (K.refs g) z).out p = some a := by
  refine and_iff_left ?_
  intro hu
  rcases List.mem_append.mp hu with hu | hu
  · obtain ⟨a, ha⟩ := e.valid.usedOut p hu
    exact Nat.not_lt_of_ge hp (e.valid.bound p a ha)
  · exact Nat.not_lt_of_ge hp (e.earlier hu)

/-- Induct from the initial store, in execution order. No proof of the final
archive, or global no-reuse promise, is needed to use this eliminator. -/
inductive Trace (K : Kernel γ α) : List γ → Store α → Prop where
  | empty : Trace K [] Store.empty
  | snoc {gs : List γ} {s : Store α} {g : γ} {z : Option α × Option α} :
      Trace K gs s → Event K s g z →
      Trace K (gs ++ [g]) (s.push (K.refs g) z)

theorem Trace.valid (h : K.Trace gs s) : s.Valid := by
  cases h with
  | empty => exact Store.valid_empty
  | snoc _ e => exact e.after

theorem Trace.exec (h : K.Trace gs s) : K.exec gs = some s := by
  induction h with
  | empty => rfl
  | snoc _ e ih => rw [exec_snoc, ih]; exact e.advance

theorem trace_of_exec (h : K.exec gs = some s) : K.Trace gs s := by
  suffices ∀ (us vs : List γ) (v : Store α), K.Trace us v →
      vs.foldlM K.advance v = some s → K.Trace (us ++ vs) s by
    simpa using this [] gs Store.empty .empty h
  intro us vs
  induction vs generalizing us with
  | nil =>
    intro v hv he
    change some v = some s at he
    cases he
    simpa using hv
  | cons a vs ih =>
    intro v hv he
    rw [List.foldlM_cons] at he
    cases ha : K.advance v a with
    | none => simp [ha] at he
    | some u =>
      obtain ⟨y, e, rfl⟩ := event_of_advance hv.valid ha
      simp only [ha, Option.bind_eq_bind, Option.bind_some] at he
      simpa using ih (us ++ [a]) _ (.snoc hv e) he

theorem exec_iff_trace : K.exec gs = some s ↔ K.Trace gs s :=
  ⟨trace_of_exec, Trace.exec⟩

theorem Trace.time (h : K.Trace gs s) : s.time = gs.length := by
  induction h with
  | empty => rfl
  | snoc _ _ ih => simp [ih]

theorem Trace.used (h : K.Trace gs s) : s.used = gs.flatMap K.refs := by
  induction h with
  | empty => rfl
  | snoc _ _ ih => simp [ih]

theorem Trace.linear (h : K.Trace gs s) : (gs.flatMap K.refs).Nodup :=
  h.used ▸ h.valid.linear

theorem Trace.initial (h : K.Trace (gs ++ hs) t) :
    ∃ s, K.Trace gs s ∧ ∀ p < 2 * s.time, t.out p = s.out p := by
  have h' := h.exec
  rw [exec_append] at h'
  cases he : K.exec gs with
  | none => simp [he] at h'
  | some u =>
    rw [he] at h'
    exact ⟨u, trace_of_exec he, fun _ hp => Store.fold_history K.refs K.eval (gs := hs) h' hp⟩

theorem Trace.record (h : K.Trace (gs ++ g :: hs) t) :
    ∃ s z, K.Trace gs s ∧ K.Event s g z ∧
      (∀ p < 2 * s.time, t.out p = s.out p) ∧
      t.out (2 * s.time) = z.1 ∧ t.out (2 * s.time + 1) = z.2 := by
  have h' : K.Trace ((gs ++ [g]) ++ hs) t := by simpa using h
  obtain ⟨u, hu, hp⟩ := h'.initial
  have hu' := hu.exec
  rw [exec_snoc] at hu'
  cases he : K.exec gs with
  | none => simp [he] at hu'
  | some v =>
    rw [he] at hu'
    have hv := trace_of_exec he
    obtain ⟨y, e, rfl⟩ := event_of_advance (g := g) hv.valid hu'
    refine ⟨v, y, hv, e, fun i hi => ?_, ?_, ?_⟩
    · exact (hp i (by simp; omega)).trans (v.push_old _ _ hi)
    · exact (hp _ (by simp)).trans (v.push_left _ _)
    · exact (hp _ (by simp; omega)).trans (v.push_right _ _)

/-- Reading only the archive at the end yields the very same local equation,
including empty second outputs. The consumed predecessors are strictly older. -/
theorem Trace.equation (h : K.Trace (gs ++ g :: hs) t) :
    (∀ p ∈ K.refs g, p < 2 * gs.length) ∧
    K.eval g t.out = some (t.out (2 * gs.length), t.out (2 * gs.length + 1)) := by
  obtain ⟨u, y, hu, e, ho, hl, hr⟩ := h.record
  rw [← hu.time, hl, hr, K.locality g t.out u.out (fun p hp => ho p (e.earlier hp))]
  exact ⟨fun _ => e.earlier, e.result⟩

theorem reject_reuse (K : Kernel γ α) (gs : List γ) (h : ¬ (gs.flatMap K.refs).Nodup) :
    K.exec gs = none := by
  cases he : K.exec gs with
  | none => rfl
  | some s => exact False.elim (h (trace_of_exec he).linear)

#print axioms exec_iff_trace
#print axioms Trace.linear
#print axioms Trace.equation
#print axioms reject_reuse

end Kernel

end CCV.Model
