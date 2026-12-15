import CCV.NoFanout.Gates
import CCV.NoFanout.Live

namespace CCV.NoFanout

open CCV.Model

variable {N : Nat} {s t u v : Store (Val N)} {x y : Nat → Bool}
  {gs pre : List (Gate N)} {g : Gate N}

/-- Same reserved addresses, holes, types and consumption history; the data
    in the two archives need not be equal, even at already-used ports. -/
structure Aligned (s t : Store (Val N)) : Prop where
  left : s.Valid
  right : t.Valid
  kinds : s.kinds = t.kinds

theorem aligned_of_runs (l : run x gs = some s) (r : run y gs = some t) : Aligned s t := by
  refine ⟨(run_linear l).2.2.2, (run_linear r).2.2.2, ?_⟩
  simpa only [l, r, Option.map_some, Option.some.injEq] using run_kinds_independent x y gs

def loadDist (x y : Nat → Bool) (gs : List (Gate N)) : Nat :=
  (gs.map (charge x y)).sum

theorem loadDist_append (x y : Nat → Bool) (gs hs : List (Gate N)) :
    loadDist x y (gs ++ hs) = loadDist x y gs + loadDist x y hs := by
  simp [loadDist]

theorem loadDist_zero (same : ∀ i, Gate.input i ∈ gs → x i = y i) : loadDist x y gs = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hz : charge x y g = 0 := by
      cases g <;> try rfl
      case input i => simp [charge, Plane.bitDist, same i (by simp)]
    have tail := ih (fun i hi => same i (List.mem_cons_of_mem _ hi))
    simp only [loadDist, List.map_cons, List.sum_cons, hz, Nat.zero_add]
    exact tail

/-- Transition bound including fresh data. The successful commits supply
    distinct live references and exclude both intra- and inter-gate reuse. -/
theorem step_bound (h : Aligned s t) (l : step x s g = some u) (r : step y t g = some v) :
    Aligned u v ∧ liveDist u v ≤ liveDist s t + charge x y g := by
  have hk : u.kinds = v.kinds := by
    have he := checkStep_eq_map_step x s g
    rw [h.kinds, checkStep_eq_map_step y, l, r] at he
    exact (Option.some.inj he).symm
  obtain ⟨z, e, rfl⟩ := Kernel.event_of_advance (K := mixed N x) (g := g) h.left l
  obtain ⟨w, f, rfl⟩ := Kernel.event_of_advance (K := mixed N y) (g := g) h.right r
  refine ⟨⟨e.after, f.after, hk⟩, ?_⟩
  have ht : s.time = t.time := congrArg (@Store.time Kind) h.kinds
  have hb := event_balance e ht w
  have hg := gate_bound (g := g) (x := x) (y := y) (v := s.out) (w := t.out) e.result f.result
  change liveDist (s.push g.refs z) (t.push g.refs w) ≤ _
  omega

theorem step_nonexpansive (h : Aligned s t) (l : step x s g = some u) (r : step x t g = some v) :
    liveDist u v ≤ liveDist s t := by
  have hz : charge x x g = 0 := by cases g <;> simp [charge, Plane.bitDist]
  simpa only [hz, Nat.add_zero] using (step_bound h l r).2

/-- Any continuation of the two archives, not just runs from the empty store. -/
theorem steps_bound (h : Aligned s t) (l : gs.foldlM (step x) s = some u)
    (r : gs.foldlM (step y) t = some v) :
    Aligned u v ∧ liveDist u v ≤ liveDist s t + loadDist x y gs := by
  induction gs generalizing s t with
  | nil =>
    cases l
    cases r
    exact ⟨h, Nat.le_refl _⟩
  | cons g gs ih =>
    rw [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at l r
    obtain ⟨a, ha, hl⟩ := l
    obtain ⟨b, hb, hr⟩ := r
    obtain ⟨hab, hg⟩ := step_bound h ha hb
    obtain ⟨huv, hs⟩ := ih hab hl hr
    refine ⟨huv, Nat.le_trans hs ?_⟩
    simp only [loadDist, List.map_cons, List.sum_cons, ← Nat.add_assoc]
    exact Nat.add_le_add_right hg _

theorem steps_nonexpansive (h : Aligned s t) (l : gs.foldlM (step x) s = some u)
    (r : gs.foldlM (step y) t = some v) (same : ∀ i, Gate.input i ∈ gs → x i = y i) :
    liveDist u v ≤ liveDist s t := by
  simpa only [loadDist_zero same, Nat.add_zero] using (steps_bound h l r).2

/-- Legality on the second store follows from the first execution and their
    common static shape. No second success or distance promise is needed. -/
theorem continue_aligned (h : Aligned s t) (l : gs.foldlM (step x) s = some u)
    (y : Nat → Bool) : ∃ v, gs.foldlM (step y) t = some v ∧
      Aligned u v ∧ liveDist u v ≤ liveDist s t + loadDist x y gs := by
  have he := foldlM_check_eq_map x gs s
  rw [h.kinds, foldlM_check_eq_map y, l, Option.map_some] at he
  obtain ⟨v, hv, _⟩ := Option.map_eq_some_iff.mp he
  exact ⟨v, hv, steps_bound h l hv⟩

theorem run_bound (l : run x gs = some s) (r : run y gs = some t) :
    liveDist s t ≤ loadDist x y gs := by
  have h : Aligned (Store.empty (α := Val N)) Store.empty :=
    ⟨Store.valid_empty, Store.valid_empty, rfl⟩
  have b := (steps_bound (gs := gs) (x := x) (y := y) h l r).2
  change liveDist s t ≤ 0 + _ at b
  rwa [Nat.zero_add] at b

theorem wellTyped_bound (hw : WellTyped gs) (x y : Nat → Bool) :
    ∃ s t, run x gs = some s ∧ run y gs = some t ∧ Aligned s t ∧
      liveDist s t ≤ loadDist x y gs := by
  obtain ⟨s, l⟩ := (wellTyped_iff_run x gs).mp hw
  obtain ⟨t, r⟩ := (wellTyped_iff_run y gs).mp hw
  exact ⟨s, t, l, r, aligned_of_runs l r, run_bound l r⟩

theorem run_suffix (l₀ : run x pre = some s) (r₀ : run y pre = some t)
    (l : run x (pre ++ gs) = some u) (r : run y (pre ++ gs) = some v) :
    liveDist u v ≤ liveDist s t + loadDist x y gs := by
  rw [run_append, l₀, Option.bind_some] at l
  rw [run_append, r₀, Option.bind_some] at r
  exact (steps_bound (aligned_of_runs l₀ r₀) l r).2

theorem run_nonexpansive (l₀ : run x pre = some s) (r₀ : run y pre = some t)
    (l : run x (pre ++ gs) = some u) (r : run y (pre ++ gs) = some v)
    (same : ∀ i, Gate.input i ∈ gs → x i = y i) : liveDist u v ≤ liveDist s t := by
  simpa only [loadDist_zero same, Nat.add_zero] using run_suffix l₀ r₀ l r

#print axioms step_bound
#print axioms step_nonexpansive
#print axioms steps_bound
#print axioms steps_nonexpansive
#print axioms continue_aligned
#print axioms run_bound
#print axioms wellTyped_bound
#print axioms run_nonexpansive

end CCV.NoFanout
