import CCV.NoFanout.Distance
import CCV.Model.Balance
import CCV.Model.Semantics
import CCV.Model.Checking

namespace CCV.NoFanout

open CCV.Model

variable {N : Nat} {s t : Store (Val N)}

/-- At equal kinds the masks, reserved slots and live wire types coincide. -/
theorem live_iff (hk : s.kinds = t.kinds) (p : Nat) : s.Live p ↔ t.Live p := by
  have erase (u : Store (Val N)) : u.Live p ↔ u.kinds.Live p := by
    simp only [Store.Live, Store.kinds, ← Option.isSome_iff_exists, Option.isSome_map]
  rw [erase s, erase t, hk]

/-- Sum over the unused addresses; empty reservations contribute zero. The
    left mask suffices, since the execution results have equal `Store.kinds`. -/
def liveDist (s t : Store (Val N)) : Nat :=
  ((List.range (2 * s.time)).map fun p =>
    if p ∈ s.used then 0 else cellDist (s.out p) (t.out p)).sum

def slotsDist (s t : Store (Val N)) (ps : List Nat) : Nat :=
  (ps.map fun p => cellDist (s.out p) (t.out p)).sum

theorem slotsDist_perm (s t : Store (Val N)) {ps qs : List Nat} (h : ps.Perm qs) :
    slotsDist s t ps = slotsDist s t qs := by
  induction h with
  | nil => rfl
  | cons p _ ih => exact congrArg (cellDist (s.out p) (t.out p) + ·) ih
  | swap => exact Nat.add_left_comm _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

@[simp] theorem cellDist_self (a : Option (Val N)) : cellDist a a = 0 := by
  rcases a with _ | (_ | _) <;> simp [cellDist, Plane.bitDist]

theorem liveDist_zero (h : ∀ p, s.Live p → s.out p = t.out p) : liveDist s t = 0 := by
  have zero (p : Nat) : (if p ∈ s.used then 0 else cellDist (s.out p) (t.out p)) = 0 := by
    split
    · rfl
    · rename_i hu
      cases ho : s.out p with
      | none => rfl
      | some a => rw [← ho, h p ⟨⟨a, ho⟩, hu⟩, cellDist_self]
  have zeros (ps : List Nat) : (ps.map fun _ => 0).sum = 0 := by
    induction ps <;> simp [*]
  simp only [liveDist, zero, zeros]

/-- Project each occupied archive cell to its distance, keeping exactly the
    original support. This lets `Store.Valid.partition` account for consumption. -/
private theorem partition (hs : s.Valid) (t : Store (Val N)) :
    liveDist s t + slotsDist s t s.used = slotsDist s t (List.range (2 * s.time)) := by
  let d : Store Nat := ⟨s.time,
    fun p => (s.out p).map (fun _ => cellDist (s.out p) (t.out p)), s.used⟩
  have hd : d.Valid := by
    refine ⟨?_, ?_, hs.linear⟩
    · intro p a ha
      obtain ⟨b, hb, _⟩ := Option.map_eq_some_iff.mp ha
      exact hs.bound p b hb
    · intro p hp
      obtain ⟨a, ha⟩ := hs.usedOut p hp
      exact ⟨_, Option.map_eq_some_iff.mpr ⟨a, ha, rfl⟩⟩
  have hw (p : Nat) : weight id (d.out p) = cellDist (s.out p) (t.out p) := by
    dsimp [d]
    cases s.out p <;> rfl
  simpa only [liveDist, slotsDist, Store.liveWeight, Store.archive, Store.total, hw,
    show d.used = s.used from rfl,
    show d.time = s.time from rfl] using hd.partition id

theorem mark_valid {α : Type} {a : Store α} (ha : a.Valid) {ps : List Nat} (hd : ps.Nodup)
    (hl : ∀ p ∈ ps, a.Live p) : ({a with used := a.used ++ ps} : Store α).Valid := by
  refine ⟨ha.bound, ?_, List.pairwise_append.mpr ⟨ha.linear, hd, ?_⟩⟩
  · intro p hp
    exact (List.mem_append.mp hp).elim (ha.usedOut p) (fun h => (hl p h).1)
  · intro a ha b hb he
    exact (hl b hb).2 (he ▸ ha)

/-- Removing distinct, currently available ports debits their distance once. -/
theorem take_live (hs : s.Valid) (t : Store (Val N)) {ps : List Nat} (hd : ps.Nodup)
    (hl : ∀ p ∈ ps, s.Live p) :
    liveDist {s with used := s.used ++ ps} t + slotsDist s t ps = liveDist s t := by
  let u := {s with used := s.used ++ ps}
  have hu : u.Valid := mark_valid hs hd hl
  have hm : slotsDist u t u.used = slotsDist s t s.used + slotsDist s t ps := by
    simp [slotsDist, u]
  have a := partition hu t
  rw [hm] at a
  have b := partition hs t
  change liveDist u t + _ = slotsDist s t (List.range (2 * s.time)) at a
  change liveDist u t + _ = _
  omega

theorem slotsDist_le (hs : s.Valid) (t : Store (Val N)) {ps : List Nat} (hd : ps.Nodup)
    (hl : ∀ p ∈ ps, s.Live p) : slotsDist s t ps ≤ liveDist s t := by
  rw [← take_live hs t hd hl]
  exact Nat.le_add_left _ _

/-- Any repetition-free enumeration of the live frontier gives the same sum. -/
theorem liveDist_eq_slotsDist (hs : s.Valid) (t : Store (Val N)) {ps : List Nat}
    (hd : ps.Nodup) (live : ∀ p, s.Live p ↔ p ∈ ps) : liveDist s t = slotsDist s t ps := by
  have empty : liveDist {s with used := s.used ++ ps} t = 0 := by
    apply liveDist_zero
    rintro p ⟨ho, hu⟩
    have mem := (live p).mp ⟨ho, fun h => hu (List.mem_append_left _ h)⟩
    exact False.elim (hu (List.mem_append_right _ mem))
  rw [← take_live hs t hd (fun p hp => (live p).mpr hp), empty, Nat.zero_add]

/-- Exact two-execution balance at an actual consuming gate. -/
theorem event_balance {x : Nat → Bool} {g : Gate N} {z}
    (e : (mixed N x).Event s g z) (ht : s.time = t.time)
    (w : Option (Val N) × Option (Val N)) :
    liveDist (s.push g.refs z) (t.push g.refs w) + refDist s.out t.out g =
      liveDist s t + outDist z w := by
  have old (p : Nat) (hp : p ∈ s.used ++ g.refs) : p < 2 * s.time := by
    rcases List.mem_append.mp hp with hu | hr
    · obtain ⟨a, ha⟩ := e.valid.usedOut p hu
      exact e.valid.bound p a ha
    · exact e.earlier hr
  have left : 2 * s.time ∉ s.used ++ g.refs := fun h => Nat.lt_irrefl _ (old _ h)
  have right : 2 * s.time + 1 ∉ s.used ++ g.refs := by
    intro h
    have := old _ h
    omega
  have prev : ((List.range (2 * s.time)).map fun p =>
      if p ∈ s.used ++ g.refs then 0 else
        cellDist ((s.push g.refs z).out p) ((t.push g.refs w).out p)).sum =
      liveDist {s with used := s.used ++ g.refs} t := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    have lt := List.mem_range.mp hp
    rw [s.push_old _ _ lt, t.push_old _ _ (ht ▸ lt)]
  have add : liveDist (s.push g.refs z) (t.push g.refs w) =
      liveDist {s with used := s.used ++ g.refs} t + outDist z w := by
    unfold liveDist
    rw [Store.push_time, show 2 * (s.time + 1) = 2 * s.time + 1 + 1 by omega,
      List.range_succ, List.range_succ]
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Store.push_used, ite_eq_right left, ite_eq_right right, Store.push_left,
      Store.push_right, Nat.add_assoc, outDist]
    refine congr (congrArg Nat.add prev) ?_
    rw [ht, Store.push_left, Store.push_right]
  rw [add, ← take_live e.valid t (ps := g.refs) e.distinct e.live]
  exact Nat.add_right_comm _ _ _

#print axioms take_live
#print axioms slotsDist_perm
#print axioms liveDist_eq_slotsDist
#print axioms event_balance

end CCV.NoFanout
