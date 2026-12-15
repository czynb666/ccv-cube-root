import CCV.NoFanout.Copies
import CCV.Model.Archive
import CCV.Model.BoolEmbed

namespace CCV.NoFanout

open CCV.Model

variable {w : Nat} {x y : Nat → Bool} {src : Fin w → Nat} {cs : List (Fin w × Fin w)}
  {s t : Store Bool} {p : Nat}

private theorem live_length {ps : List Nat} (hs : s.Valid) (hd : ps.Nodup)
    (hl : ∀ p ∈ ps, s.Live p) : ps.length ≤ s.liveCount := by
  have a := (mark_valid hs hd hl).count
  have b := hs.count
  change _ + (s.used ++ ps).length = s.portCount at a
  rw [List.length_append] at a
  omega

private theorem matches_run (l : bRun x (Named.compile src cs) = some s) :
    Named.Matches cs (Named.run (fun j => x (src j)) cs) s := by
  obtain ⟨u, hu, hm⟩ := Named.simulate x src cs
  rw [l, Option.some.injEq] at hu
  exact hu.symm ▸ hm

private theorem current_nodup (cs : List (Fin w × Fin w)) :
    ((List.finRange w).map (Named.port cs)).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun ne he => ne (Named.port_injective cs he)) (List.nodup_finRange w)

/-- The `w` current addresses exhaust the live part of the much larger archive. -/
theorem named_live_iff (l : bRun x (Named.compile src cs) = some s) :
    s.Live p ↔ ∃ i, p = Named.port cs i := by
  let ps := (List.finRange w).map (Named.port cs)
  have hm := matches_run l
  have hl (i : Fin w) : s.Live (Named.port cs i) := ⟨⟨_, hm.value i⟩, hm.live i⟩
  constructor
  · intro hp
    by_cases mem : p ∈ ps
    · obtain ⟨i, _, hi⟩ := List.mem_map.mp mem
      exact ⟨i, hi.symm⟩
    have nd : (p :: ps).Nodup := List.nodup_cons.mpr ⟨mem, current_nodup cs⟩
    have h := live_length (bRun_linear l).2.2.2 nd (by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hp
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
      exact hl i)
    rw [(Named.archive_counts l).1] at h
    simp [ps] at h
    exact False.elim (Nat.not_succ_le_self _ h)
  · rintro ⟨i, rfl⟩
    exact hl i

def wireDist (a b : Fin w → Bool) : Nat :=
  ((List.finRange w).map fun i => Plane.bitDist (a i) (b i)).sum

/-- Reading old addresses is legitimate, but only the current ones contribute
    to the distance between two compiled wire vectors. -/
theorem named_dist (N : Nat) (l : bRun x (Named.compile src cs) = some s)
    (r : bRun y (Named.compile src cs) = some t) :
    liveDist (s.embed N) (t.embed N) =
      wireDist (Named.run (fun j => x (src j)) cs) (Named.run (fun j => y (src j)) cs) := by
  let ps := (List.finRange w).map (Named.port cs)
  have live (p : Nat) : (s.embed N).Live p ↔ p ∈ ps := by
    have embed : (s.embed N).Live p ↔ s.Live p := by
      simp only [Store.Live, Store.embed_out, Store.embed_used, ← Option.isSome_iff_exists,
        Option.isSome_map]
    rw [embed, named_live_iff l]
    simp [ps, eq_comm]
  have hs := (run_linear ((run_embed_some_iff N x _ s).mpr l)).2.2.2
  rw [liveDist_eq_slotsDist hs (t.embed N) (current_nodup cs) live]
  simp only [slotsDist, List.map_map, Function.comp_def, Store.embed_out, (matches_run l).value,
    (matches_run r).value, Option.map_some, cellDist, wireDist]

private theorem compiled_loads (N : Nat) (src : Fin w → Nat) (cs : List (Fin w × Fin w))
    (x y : Nat → Bool) :
    loadDist x y ((Named.compile src cs).map (BGate.embed N)) =
      wireDist (fun j => x (src j)) (fun j => y (src j)) := by
  induction cs using Named.snocInduction with
  | nil =>
    have hs : List.ofFn src = (List.finRange w).map src := by
      apply List.ext_getElem (by simp)
      intro i hi hj
      rw [List.getElem_ofFn, List.getElem_map, List.getElem_finRange]
      rfl
    rw [Named.compile_initial, hs]
    simp only [loadDist, List.map_map, Function.comp_def, BGate.embed, charge, wireDist]
  | snoc cs g ih =>
    rw [Named.compile_snoc, List.map_append, loadDist_append, ih]
    unfold Named.emit
    split <;> rfl

theorem named_nonexpansive (src : Fin w → Nat) (cs : List (Fin w × Fin w)) (x y : Nat → Bool) :
    wireDist (Named.run (fun j => x (src j)) cs) (Named.run (fun j => y (src j)) cs) ≤
      wireDist (fun j => x (src j)) (fun j => y (src j)) := by
  obtain ⟨s, l, _⟩ := Named.simulate x src cs
  obtain ⟨t, r, _⟩ := Named.simulate y src cs
  have h := run_bound ((run_embed_some_iff 3 x _ s).mpr l) ((run_embed_some_iff 3 y _ t).mpr r)
  rwa [named_dist 3 l r, compiled_loads] at h

/-- There is no bound on the number of distinct live copies obtained by
    reloading one *external* input at fresh addresses. -/
theorem external_reloads (N k i : Nat) (x : Nat → Bool) :
    ∃ s, run x (List.replicate k (Gate.input (N := N) i)) = some s ∧
      s.used = [] ∧ ∀ j < k, LiveBit s (2 * j) (x i) := by
  obtain ⟨s, h, _, hu, ho⟩ := Named.load_inputs x (List.replicate k i)
  refine ⟨s.embed N, ?_, hu, ?_⟩
  · simpa [BGate.embed] using (run_embed_some_iff N x _ s).mpr h
  · intro j hj
    have out : s.out (2 * j) = some (x i) := by
      rw [ho j (by simpa using hj), List.getElem_replicate]
    simp [LiveBit, Store.Live, out, hu]

#print axioms named_live_iff
#print axioms named_dist
#print axioms named_nonexpansive
#print axioms external_reloads

end CCV.NoFanout
