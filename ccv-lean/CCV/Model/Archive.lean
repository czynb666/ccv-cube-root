import CCV.Model.Named
import CCV.Model.Counts

namespace CCV.Model.Named

variable {w : Nat} {x : Nat → Bool} {src : Fin w → Nat} {cs : List (Fin w × Fin w)}
  {s : Store Bool} {p : Nat} {b : Bool}

theorem compile_initial (src : Fin w → Nat) :
    compile src [] = (List.ofFn src).map BGate.input := by
  change (List.ofFn src).map BGate.input ++ [] = _
  exact List.append_nil _

theorem compile_stats (src : Fin w → Nat) (cs : List (Fin w × Fin w)) :
    (compile src cs).countP BGate.isLoad = w ∧ (compile src cs).countP BGate.isDrop = 0 ∧
    ((compile src cs).flatMap BGate.refs).length = 2 * count cs := by
  induction cs using snocInduction with
  | nil =>
    have stats (ns : List Nat) : (ns.map BGate.input).countP BGate.isLoad = ns.length ∧
        (ns.map BGate.input).countP BGate.isDrop = 0 ∧
        (ns.map BGate.input).flatMap BGate.refs = [] := by
      induction ns with
      | nil => decide
      | cons n ns ih => simp [List.countP_cons, BGate.isLoad, BGate.isDrop, BGate.refs, ih]
    obtain ⟨a, b', c⟩ := stats (List.ofFn src)
    rw [compile_initial, a, b', c]
    simp [count]
  | snoc cs g ih =>
    obtain ⟨u, v⟩ := g
    rw [compile_snoc, List.countP_append, List.countP_append, List.flatMap_append,
      List.length_append, ih.1, ih.2.1, ih.2.2, count_snoc]
    by_cases huv : u = v <;>
      simp [emit, huv, BGate.isLoad, BGate.isDrop, BGate.refs, Nat.mul_add]

/-- Counts distinguish real outputs from the two reserved addresses per record. -/
theorem archive_counts (h : bRun x (compile src cs) = some s) :
    s.liveCount = w ∧ s.used.length = 2 * count cs ∧ s.portCount = w + 2 * count cs := by
  obtain ⟨loads, drops, used⟩ := compile_stats src cs
  obtain ⟨a, b', _⟩ := bRun_counts h
  rw [loads, drops, Nat.add_zero] at a
  rw [a, used] at b'
  exact ⟨a, by rw [(bRun_linear h).2.1, used], b'.symm⟩

private theorem load_address (ns : List Nat) (h : bRun x (ns.map BGate.input) = some s)
    (ho : s.out p = some b) : p % 2 = 0 := by
  induction ns using snocInduction generalizing s with
  | nil =>
    change some Store.empty = some s at h
    cases h; cases ho
  | snoc ns n ih =>
    obtain ⟨u, hu, _⟩ := load_inputs x ns
    rw [List.map_append, List.map_singleton, bRun_snoc, hu] at h
    change bStep x u (.input n) = some s at h
    obtain ⟨_, _, z, hz, rfl⟩ := Store.commit_some_iff.mp h
    have he : z = (some (x n), none) := (Option.some.inj hz).symm
    subst z
    simp only [Store.push] at ho
    split at ho
    · omega
    · split at ho
      · cases ho
      · exact ih hu ho

theorem origin (h : bRun x (compile src cs) = some s) (ho : s.out p = some b) :
    ∃ t ≤ cs.length, ∃ i, p = port (cs.take t) i := by
  induction cs using snocInduction generalizing s with
  | nil =>
    have ht := (bRun_linear h).1
    rw [compile_length] at ht
    change s.time = w + 0 at ht
    have hb := (bRun_linear h).2.2.2.bound _ _ ho
    rw [compile_initial] at h
    have hp := load_address _ h ho
    refine ⟨0, Nat.zero_le _, ⟨p / 2, by omega⟩, ?_⟩
    rw [List.take_zero, port_nil]
    dsimp; omega
  | snoc cs g ih =>
    obtain ⟨a, c⟩ := g
    obtain ⟨u, hu, hm⟩ := simulate x src cs
    have ht := (bRun_linear h).1
    have hb := (bRun_linear h).2.2.2.bound _ _ ho
    rw [compile_length, count_snoc] at ht
    by_cases hp : p < 2 * (w + count cs)
    · obtain ⟨gs, hg⟩ := compile_prefix src cs [(a, c)]
      rw [hg] at h
      have old := bRun_history hu h (p := p) (by rw [hm.time]; exact hp)
      obtain ⟨t, hle, i, hi⟩ := ih hu (old.symm.trans ho)
      refine ⟨t, by simp; omega, i, ?_⟩
      rw [List.take_append_of_le_length hle, hi]
    · have hac : a ≠ c := by intro he; rw [ite_eq_left he] at ht; omega
      rw [ite_eq_right hac] at ht
      refine ⟨(cs ++ [(a, c)]).length, Nat.le_refl _, ?_⟩
      rw [List.take_length]
      by_cases he : p = 2 * (w + count cs)
      · exact ⟨a, by simp [port_snoc, hac, he]⟩
      · exact ⟨c, by simp [port_snoc, hac, Ne.symm hac]; omega⟩

/-- Exact graph of the full archive, including initial and already-consumed ports. -/
theorem archive_iff (h : bRun x (compile src cs) = some s) :
    s.out p = some b ↔ ∃ t ≤ cs.length, ∃ i, p = port (cs.take t) i ∧
      b = run (fun j => x (src j)) (cs.take t) i := by
  constructor
  · intro ho
    obtain ⟨t, ht, i, rfl⟩ := origin h ho
    exact ⟨t, ht, i, rfl, Option.some.inj (ho.symm.trans (query h t i))⟩
  · rintro ⟨t, _, i, rfl, rfl⟩
    exact query h t i

#print axioms compile_stats
#print axioms archive_counts
#print axioms archive_iff

end CCV.Model.Named
