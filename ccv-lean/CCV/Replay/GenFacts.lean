import CCV.Replay.GenCore

namespace CCV.Replay.Gen

variable {g : Gen} {p : List Bool} {q : Option Bool} {a b : g.Cfg}

theorem step_none_iff : g.step a = none ↔ ∃ t out, a = g.stop t out := by
  cases a with
  | stopped t out => exact ⟨fun _ => ⟨t, out, rfl⟩, fun _ => rfl⟩
  | active p r q pc x y =>
    rw [step]
    cases g.table pc q r.head? x.head? y.head? <;> cases y <;> simp [stop]

def ReadOnly (g : Gen) (params : List Bool) (query : Option Bool) : g.Cfg → Prop
  | .active p r q _ _ _ => p = params ∧ q = query ∧ ∃ seen, p = seen ++ r
  | .stopped _ _ => True

theorem readOnly_start (g : Gen) (p : List Bool) (q : Option Bool) (addr : List Bool) :
    g.ReadOnly p q (g.start p q addr) := ⟨rfl, rfl, [], rfl⟩

private theorem Move.suffix (m : Move) {r : List Bool} (h : ∃ seen, p = seen ++ r) :
    ∃ seen, p = seen ++ m.read p r := by
  cases m with
  | stay => exact h
  | rewind => exact ⟨[], rfl⟩
  | next =>
    obtain ⟨seen, rfl⟩ := h
    cases r with
    | nil => exact ⟨seen, rfl⟩
    | cons x xs => exact ⟨seen ++ [x], by simp [Move.read]⟩

theorem ReadOnly.next (ha : g.ReadOnly p q a) (h : g.step a = some b) : g.ReadOnly p q b := by
  cases a with
  | stopped => cases h
  | active p' r q' pc x y =>
    cases e : g.table pc q' r.head? x.head? y.head? with
    | go k m u v =>
      simp only [step, e, Option.some.injEq] at h
      subst b
      exact ⟨ha.1, ha.2.1, m.suffix ha.2.2⟩
    | finish t =>
      cases y <;> simp only [step, e, Option.some.injEq] at h <;> subst b
      · exact True.intro
      · exact ha

theorem ReadOnly.run {space : Nat} (ha : g.ReadOnly p q a)
    (r : Run g.step g.cost space a b) : g.ReadOnly p q b := by
  induction r with
  | refl => exact ha
  | cons h _ _ ih => exact ih (ha.next h)

private theorem Edit.bound (e : Edit) (xs : List Bool) :
    (e.apply xs).length ≤ xs.length + 1 ∧ xs.length ≤ (e.apply xs).length + 1 := by
  cases e <;> cases xs <;> simp [Edit.apply] <;> omega

theorem step_cost (h : g.step a = some b) :
    g.cost b ≤ g.cost a + 2 ∧ g.cost a ≤ g.cost b + 2 := by
  cases a with
  | stopped => cases h
  | active p r q pc x y =>
    cases e : g.table pc q r.head? x.head? y.head? with
    | go k m u v =>
      simp only [step, e, Option.some.injEq] at h
      subst b
      have hu := u.bound x
      have hv := v.bound y
      simp only [cost]
      omega
    | finish t =>
      cases y <;> simp only [step, e, Option.some.injEq] at h <;> subst b <;> simp [cost, stop]

variable {d : Dag} {w space : Nat}

theorem Realizes.width_le (h : g.Realizes p d w space) (hd : 0 < d.size) : w ≤ space := by
  simpa using (h 0 hd none).start_le

theorem Realizes.mono (h : g.Realizes p d w space) {s : Nat} (le : space ≤ s) :
    g.Realizes p d w s := fun i hi q => (h i hi q).mono le

#print axioms ReadOnly.run
#print axioms step_cost
#print axioms Realizes.width_le

end CCV.Replay.Gen
