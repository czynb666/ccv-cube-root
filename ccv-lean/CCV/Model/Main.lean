import CCV.Model.Archive
import CCV.Model.Queries
import CCV.Model.Refinement

namespace CCV.Model

/-- A local simulation and local decoding law suffice for all ports, not just
the ones left unconsumed at termination. The target alphabet is arbitrary. -/
theorem WellTyped.readout {N : Nat} {gs : List (Gate N)} (h : WellTyped gs)
    (x : Nat → Bool) {β : Type} {f : Kernel.LocalEval (Gate N) β}
    {R : Nat → Val N → β → Prop} (rule : (mixed N x).LocalRule f R)
    (read : Nat → β → Val N) (correct : ∀ p a b, R p a b → read p b = a) :
    ∃ s t, run x gs = some s ∧ (mixed N x).replay f gs = some t ∧ t.used = s.used ∧
      ∀ p, (t.out p).map (read p) = s.out p := by
  obtain ⟨s, hs⟩ := (wellTyped_iff_run x gs).mp h
  obtain ⟨t, ht, hu, ho⟩ := (run_iff_trace.mp hs).readout rule read correct
  exact ⟨s, t, hs, ht, hu, ho⟩

namespace Named

variable {w : Nat} {x : Nat → Bool} {src : Fin w → Nat} {cs : List (Fin w × Fin w)}

def address (cs : List (Fin w × Fin w)) (q : Nat × Fin w) : Nat := port (cs.take q.1) q.2

def answer (v : Fin w → Bool) (cs : List (Fin w × Fin w)) (q : Nat × Fin w) : Bool :=
  run v (cs.take q.1) q.2

theorem batch {s} (h : bRun x (compile src cs) = some s) (qs : List (Nat × Fin w)) :
    s.observe (qs.map (address cs)) = some (qs.map (answer (fun i => x (src i)) cs)) := by
  unfold Store.observe
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.map_cons, List.mapM_cons, ih, show s.out (address cs q) = _ from query h q.1 q.2]
    rfl

theorem accepts_batch (P c : Nat) (src : Fin w → Nat) (cs : List (Fin w × Fin w))
    (qs : List (Nat × Fin w)) :
    bAccepts P c (compile src cs) (qs.map (address cs)) = true ↔
      w + count cs ≤ P ∧ count cs ≤ c := by
  rw [bAccepts_iff (fun _ => false), compile_length, compile_count]
  obtain ⟨s, hs, _⟩ := simulate (fun _ => false) src cs
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, s, hs, by rw [batch hs]; rfl⟩⟩

/-- The input array can be exactly as long as the wire vector. -/
def assignment (v : Fin w → Bool) (i : Nat) : Bool := if h : i < w then v ⟨i, h⟩ else false

theorem ordinary (v : Fin w → Bool) (cs : List (Fin w × Fin w)) :
    ∃ s, bRun (assignment v) (compile Fin.val cs) = some s ∧
      s.time = w + count cs ∧ s.liveCount = w ∧ s.used.length = 2 * count cs ∧
      s.portCount = w + 2 * count cs ∧
      (∀ qs : List (Nat × Fin w), s.observe (qs.map (address cs)) = some (qs.map (answer v cs))) ∧
      (∀ p b, s.out p = some b ↔ ∃ t ≤ cs.length, ∃ i,
        p = port (cs.take t) i ∧ b = run v (cs.take t) i) := by
  obtain ⟨s, h, m⟩ := simulate (assignment v) Fin.val cs
  obtain ⟨live, used, ports⟩ := archive_counts h
  have hv : (fun i : Fin w => assignment v i.val) = v := by funext i; simp [assignment]
  refine ⟨s, h, m.time, live, used, ports, fun qs => ?_, fun p b => ?_⟩
  · simpa only [hv] using batch h qs
  · simpa only [hv] using archive_iff (p := p) (b := b) h

/-- Complete compilation into the mixed language. No well-formedness, no-fanout,
or distinct-address hypothesis is imposed on the list of named pairs. -/
theorem compile_mixed (N : Nat) (x : Nat → Bool) (src : Fin w → Nat)
    (cs : List (Fin w × Fin w)) :
    let gs := (compile src cs).map (BGate.embed N)
    WellTyped gs ∧ gs.length = w + count cs ∧ gs.countP Gate.isCmp = count cs ∧
    ∃ s, CCV.Model.run x gs = some s ∧ (gs.flatMap Gate.refs).Nodup ∧
      (∀ t i, s.out (port (cs.take t) i) = some (.bit (run (fun j => x (src j)) (cs.take t) i))) ∧
      (∀ p a, s.out p = some a ↔ ∃ t ≤ cs.length, ∃ i, p = port (cs.take t) i ∧
        a = .bit (run (fun j => x (src j)) (cs.take t) i)) := by
  obtain ⟨s, h, _⟩ := simulate x src cs
  have hm := (run_embed_some_iff N x _ s).mpr h
  refine ⟨(bWellTyped_iff N x _).mpr ⟨s, h⟩, by rw [List.length_map, compile_length],
    by rw [countP_embed, compile_count], s.embed N, hm, (run_linear hm).2.2.1, ?_, ?_⟩
  · intro t i
    rw [Store.embed_out, query h t i]; rfl
  · intro p a
    rw [Store.embed_out, Option.map_eq_some_iff]
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨t, ht, i, hi, rfl⟩ := (archive_iff h).mp hb
      exact ⟨t, ht, i, hi, rfl⟩
    · rintro ⟨t, _, i, rfl, rfl⟩
      exact ⟨_, query h t i, rfl⟩

-- The identical-name record costs nothing. The first and last requests
-- both refer to an initial port that is consumed by the subsequent comparison.
example : bAccepts 3 1 (compile Fin.val ([(0, 0), (0, 1)] : List (Fin 2 × Fin 2)))
    [0, 4, 5, 0] = true := by decide

#print axioms WellTyped.readout
#print axioms batch
#print axioms accepts_batch
#print axioms ordinary
#print axioms compile_mixed

end Named

end CCV.Model
