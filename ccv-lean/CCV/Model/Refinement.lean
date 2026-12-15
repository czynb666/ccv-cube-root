import CCV.Model.Linear

namespace CCV.Model

variable {γ α β : Type}

/-- A pointwise relation preserves holes as well as occupied slots. -/
inductive SlotRel (R : α → β → Prop) : Option α → Option β → Prop where
  | absent : SlotRel R none none
  | present {a : α} {b : β} : R a b → SlotRel R (some a) (some b)

theorem SlotRel.witness {R : α → β → Prop} {u v} (h : SlotRel R u v) {a}
    (hu : u = some a) : ∃ b, v = some b ∧ R a b := by
  subst u
  cases h with
  | present hr => exact ⟨_, rfl, hr⟩

structure Related (R : Nat → α → β → Prop) (s : Store α) (t : Store β) : Prop where
  time : t.time = s.time
  used : t.used = s.used
  slot : ∀ p, SlotRel (R p) (s.out p) (t.out p)

variable {R : Nat → α → β → Prop} {s : Store α} {t : Store β}

theorem Related.push (h : Related R s t) (ps : List Nat)
    {z : Option α × Option α} {y : Option β × Option β}
    (hl : SlotRel (R (2 * s.time)) z.1 y.1) (hr : SlotRel (R (2 * s.time + 1)) z.2 y.2) :
    Related R (s.push ps z) (t.push ps y) := by
  refine ⟨by simp [h.time], by simp [h.used], ?_⟩
  intro p
  simp only [Store.push, h.time]
  split
  · subst p; exact hl
  · split
    · subst p; exact hr
    · exact h.slot p

theorem Related.live_iff (h : Related R s t) (p : Nat) : s.Live p ↔ t.Live p := by
  simp only [Store.Live, h.used]
  have slot := h.slot p
  generalize s.out p = a, t.out p = b at slot ⊢
  cases slot <;> simp

theorem Related.decode (h : Related R s t) (read : Nat → β → α)
    (correct : ∀ p a b, R p a b → read p b = a) (p : Nat) :
    (t.out p).map (read p) = s.out p := by
  have slot := h.slot p
  generalize s.out p = a, t.out p = b at slot ⊢
  cases slot with
  | absent => rfl
  | present hr => exact congrArg some (correct p _ _ hr)

namespace Kernel

abbrev LocalEval (γ β : Type) := Nat → γ → (Nat → Option β) → Option (Option β × Option β)

/-- Only declared inputs are visible to the local operation, including in a replay. -/
def restrict (ps : List Nat) (v : Nat → Option β) (p : Nat) : Option β :=
  if p ∈ ps then v p else none

def replayStep (K : Kernel γ α) (f : LocalEval γ β) (u : Store β) (g : γ) :
    Option (Store β) :=
  u.commit (K.refs g) (f u.time g (restrict (K.refs g) u.out))

def replay (K : Kernel γ α) (f : LocalEval γ β) (gs : List γ) : Option (Store β) :=
  gs.foldlM (K.replayStep f) Store.empty

/-- The only simulation obligation: given one legal operation and related values
at each actual input, produce related outputs. No run of the target is assumed. -/
def LocalRule (K : Kernel γ α) (f : LocalEval γ β) (R : Nat → α → β → Prop) : Prop :=
  ∀ s g z, K.Event s g z → ∀ v : Nat → Option β,
    (∀ p ∈ K.refs g, ∃ a b, s.out p = some a ∧ v p = some b ∧ R p a b) →
    ∃ y, f s.time g (restrict (K.refs g) v) = some y ∧
      SlotRel (R (2 * s.time)) z.1 y.1 ∧ SlotRel (R (2 * s.time + 1)) z.2 y.2

variable {K : Kernel γ α} {f : LocalEval γ β} {gs : List γ}

theorem Trace.simulate (h : K.Trace gs s) (rule : K.LocalRule f R) :
    ∃ t, K.replay f gs = some t ∧ Related R s t := by
  induction h with
  | empty => exact ⟨Store.empty, rfl, rfl, rfl, fun _ => .absent⟩
  | @snoc pre u g z _ e ih =>
    obtain ⟨w, hw, rel⟩ := ih
    have inputs : ∀ p ∈ K.refs g, ∃ a b, u.out p = some a ∧ w.out p = some b ∧ R p a b := by
      intro p hp
      obtain ⟨a, ha⟩ := (e.live p hp).1
      obtain ⟨b, hb, hr⟩ := (rel.slot p).witness ha
      exact ⟨a, b, ha, hb, hr⟩
    obtain ⟨y, hy, hl, hr⟩ := rule u g z e w.out inputs
    refine ⟨w.push (K.refs g) y, ?_, rel.push _ hl hr⟩
    have snoc : K.replay f (pre ++ [g]) = (K.replay f pre).bind
        (fun v => K.replayStep f v g) := by simp [replay, List.foldlM_append]
    rw [snoc, hw]
    change K.replayStep f w g = _
    apply Store.commit_some_iff.mpr
    rw [rel.used, rel.time]
    exact ⟨e.nodup, fun _ => e.earlier, y, hy, rfl⟩

theorem Trace.readout (h : K.Trace gs s) (rule : K.LocalRule f R) (read : Nat → β → α)
    (correct : ∀ p a b, R p a b → read p b = a) :
    ∃ t, K.replay f gs = some t ∧ t.used = s.used ∧
      ∀ p, (t.out p).map (read p) = s.out p := by
  obtain ⟨u, hu, rel⟩ := h.simulate rule
  exact ⟨u, hu, rel.used, rel.decode read correct⟩

#print axioms Trace.simulate
#print axioms Trace.readout

end Kernel

end CCV.Model
