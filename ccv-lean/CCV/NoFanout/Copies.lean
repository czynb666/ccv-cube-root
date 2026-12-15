import CCV.NoFanout.Network

namespace CCV.NoFanout

open CCV.Model

variable {N : Nat} {s t u v : Store (Val N)} {x y : Nat → Bool}
  {gs pre : List (Gate N)} {i p q : Nat}

def LiveBit (s : Store (Val N)) (p : Nat) (b : Bool) : Prop :=
  s.Live p ∧ s.out p = some (.bit b)

/-- The only change on the live frontier is an already loaded Boolean port.
    This includes equality of all live plane auxiliaries, without requiring
    equality of consumed historical values. -/
structure OneBit (s t : Store (Val N)) (i : Nat) : Prop where
  low : LiveBit s i false
  high : LiveBit t i true
  aux : ∀ p, p ≠ i → s.Live p → s.out p = t.out p

theorem OneBit.dist (b : OneBit s t i) (hs : s.Valid) : liveDist s t = 1 := by
  have cut := take_live hs t (ps := [i]) (by simp) (by simpa using b.low.1)
  have zero : liveDist {s with used := s.used ++ [i]} t = 0 := by
    apply liveDist_zero
    intro p hp
    obtain ⟨ho, hu, hn⟩ : (∃ a, s.out p = some a) ∧ p ∉ s.used ∧ p ≠ i := by
      simpa [Store.Live, not_or] using hp
    exact b.aux p hn ⟨ho, hu⟩
  rw [← cut, zero, Nat.zero_add]
  simp [slotsDist, b.low.2, b.high.2, cellDist, Plane.bitDist]

theorem cellDist_some_zero_iff (a b : Val N) :
    cellDist (some a) (some b) = 0 ↔ a = b := by
  cases a <;> cases b <;> simp [cellDist, Plane.bitDist]

def Changed (s t : Store (Val N)) (p : Nat) : Prop := s.Live p ∧ s.out p ≠ t.out p

theorem Changed.pos (hp : Changed s t p) (h : Aligned s t) :
    0 < cellDist (s.out p) (t.out p) := by
  obtain ⟨a, ha⟩ := hp.1.1
  obtain ⟨b, hb⟩ := ((live_iff h.kinds p).mp hp.1).1
  rw [ha, hb, Nat.pos_iff_ne_zero, Ne, cellDist_some_zero_iff]
  exact fun he => hp.2 (by rw [ha, hb, he])

/-- Every distinct changed live port, of either type, costs at least one. -/
theorem changed_le (h : Aligned s t) {ps : List Nat} (hd : ps.Nodup)
    (hc : ∀ p ∈ ps, Changed s t p) : ps.length ≤ liveDist s t := by
  refine Nat.le_trans ?_ (slotsDist_le h.left t hd (fun p hp => (hc p hp).1))
  clear hd
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    have h₁ := (hc p (by simp)).pos h
    have h₂ := ih (fun q hq => hc q (List.mem_cons_of_mem p hq))
    change ps.length + 1 ≤ cellDist (s.out p) (t.out p) + slotsDist s t ps
    omega

theorem changed_unique (h : Aligned s t) (d : liveDist s t ≤ 1)
    (hp : Changed s t p) (hq : Changed s t q) : p = q := by
  by_cases he : p = q
  · exact he
  have two := changed_le h (ps := [p, q]) (by simp [he]) (by simp [hp, hq])
  exact False.elim (Nat.not_succ_le_self 1 (Nat.le_trans two d))

theorem single_influence (h : Aligned s t) (b : OneBit s t i)
    (l : gs.foldlM (step x) s = some u) (r : gs.foldlM (step y) t = some v)
    (same : ∀ j, Gate.input j ∈ gs → x j = y j)
    (hp : Changed u v p) (hq : Changed u v q) : p = q := by
  have d := steps_nonexpansive h l r same
  rw [b.dist h.left] at d
  exact changed_unique (steps_bound h l r).1 d hp hq

theorem LiveBit.changed (lo : LiveBit s p false) (hi : LiveBit t p true) : Changed s t p :=
  ⟨lo.1, by rw [lo.2, hi.2]; simp⟩

/-- A common continuation cannot implement `b ↦ (b,b)` on two separately
    available ports. It may use arbitrary common loads, including planes. -/
theorem no_fanout (start : Bool → Store (Val N)) (h : Aligned (start false) (start true))
    (seed : OneBit (start false) (start true) i) (gs : List (Gate N)) (x : Nat → Bool)
    (hne : p ≠ q) :
    ¬ ∀ b : Bool, ∃ z, gs.foldlM (step x) (start b) = some z ∧
      LiveBit z p b ∧ LiveBit z q b := by
  intro copies
  obtain ⟨u, l, lp, lq⟩ := copies false
  obtain ⟨v, r, rp, rq⟩ := copies true
  exact hne (single_influence h seed l r (fun _ _ => rfl) (lp.changed rp) (lq.changed rq))

/-- The same obstruction at any cut of a concrete `run`. Only future external
    reads must agree; the prefix may have read differing data. -/
theorem run_no_fanout (l₀ : run x pre = some s) (r₀ : run y pre = some t)
    (seed : OneBit s t i) (l : run x (pre ++ gs) = some u) (r : run y (pre ++ gs) = some v)
    (same : ∀ j, Gate.input j ∈ gs → x j = y j) (hne : p ≠ q) :
    ¬ (LiveBit u p false ∧ LiveBit u q false ∧ LiveBit v p true ∧ LiveBit v q true) := by
  rintro ⟨lp, lq, rp, rq⟩
  rw [run_append, l₀, Option.bind_some] at l
  rw [run_append, r₀, Option.bind_some] at r
  exact hne (single_influence (aligned_of_runs l₀ r₀) seed l r same
    (lp.changed rp) (lq.changed rq))

/-- At most one output can depend on the varying external load when it occurs
    only once. Other external loads need only agree at the indices used. -/
theorem single_load (before : ∀ j, Gate.input j ∈ pre → x j = y j)
    (after : ∀ j, Gate.input j ∈ gs → x j = y j)
    (l : run x (pre ++ Gate.input i :: gs) = some u)
    (r : run y (pre ++ Gate.input i :: gs) = some v)
    (hp : Changed u v p) (hq : Changed u v q) : p = q := by
  apply changed_unique (aligned_of_runs l r) _ hp hq
  refine Nat.le_trans (run_bound l r) ?_
  rw [loadDist_append, loadDist_zero before, Nat.zero_add]
  change Plane.bitDist (x i) (y i) + loadDist x y gs ≤ 1
  rw [loadDist_zero after, Nat.add_zero]
  unfold Plane.bitDist
  split <;> decide

def withBit (s : Store (Val N)) (b : Bool) := s.push [] (some (.bit b), none)

private theorem const_event (hs : s.Valid) (x : Nat → Bool) (b : Bool) :
    (mixed N x).Event s (.const b) (some (.bit b), none) :=
  ⟨hs, List.nodup_nil, fun _ hp => False.elim (List.not_mem_nil hp), rfl⟩

/-- Loading the variable bit into an arbitrary common auxiliary state
    constructs the initial hypotheses of `no_fanout` from validity alone. -/
theorem withBit_spec (hs : s.Valid) :
    Aligned (withBit s false) (withBit s true) ∧
      OneBit (withBit s false) (withBit s true) (2 * s.time) := by
  have e := const_event hs (fun _ => false)
  have live (b : Bool) : LiveBit (withBit s b) (2 * s.time) b := by
    have ho : (withBit s b).out (2 * s.time) = some (.bit b) := s.push_left ..
    exact ⟨((e b).live_fresh (Nat.le_refl _)).mpr ⟨_, ho⟩, ho⟩
  refine ⟨⟨(e false).after, (e true).after, ?_⟩, live false, live true, ?_⟩
  · unfold withBit
    rw [← Store.push_kinds, ← Store.push_kinds]
    rfl
  · intro p hp _
    simp [withBit, Store.push, hp]

/-- A shared prefix can initialize any auxiliary bits or planes. Only one
    loaded bit varies, and the external assignment remains fixed throughout. -/
theorem no_const_fanout (pre post : List (Gate N)) (x : Nat → Bool) (hne : p ≠ q) :
    ¬ ∀ b : Bool, ∃ z, run x (pre ++ Gate.const b :: post) = some z ∧
      LiveBit z p b ∧ LiveBit z q b := by
  intro copies
  cases hl : run x pre with
  | none =>
    obtain ⟨_, h, _⟩ := copies false
    simp [run_append, hl] at h
  | some s =>
    have hs := (run_linear hl).2.2.2
    obtain ⟨a, b⟩ := withBit_spec hs
    apply no_fanout (withBit s) a b post x hne
    intro bit
    obtain ⟨z, hz, hz'⟩ := copies bit
    have hstep : step x s (.const bit) = some (withBit s bit) := (const_event hs x bit).advance
    rw [run_append, hl, Option.bind_some, List.foldlM_cons, Option.bind_eq_bind,
      hstep, Option.bind_some] at hz
    exact ⟨z, hz, hz'⟩

#print axioms OneBit.dist
#print axioms changed_le
#print axioms single_influence
#print axioms no_fanout
#print axioms run_no_fanout
#print axioms single_load
#print axioms withBit_spec
#print axioms no_const_fanout

end CCV.NoFanout
