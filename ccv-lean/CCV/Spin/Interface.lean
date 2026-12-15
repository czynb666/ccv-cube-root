import CCV.Spin.Ports

namespace CCV.Spin.Mixed

open CCV.Ball CCV.Model CCV.Lift.Mixed

variable {n : Nat} {V : Type} [Space V] (R : Rep n V) {g : Gate n}
    {cs ds : List (Ticket n (Mat n))} {us vs : List (Four.Cert n)}

theorem raw_inputs (h : Four.Raw g us vs) : ∀ v ∈ us, v.Valid := by
  cases h <;> simp_all [Four.Cert.Valid]

theorem raw_repr (hn : 3 ≤ n) (r : Recipe (ops R) g cs ds) (hc : ∀ c ∈ cs, Formed (ops R) c) :
    ∃ us vs, Four.Raw g us vs ∧ cs = us.map ticket ∧ ds = vs.map ticket := by
  have hn2 : 2 ≤ n := by omega
  cases r with
  | @neg c b p ht =>
    obtain ⟨x,hx,rfl⟩ := recover_bit R hn2 ht (hc c (.head _))
    exact ⟨_, _, .neg p b hx, rfl, by cases b <;> rfl⟩
  | @dual c s p ht =>
    obtain ⟨u,hu,rfl,rfl⟩ := recover_plane R hn2 ht (hc c (.head _))
    exact ⟨_, _, .dual p hu, rfl, by rw [dual R hu]; rfl⟩
  | @cmp c d b e p q ht ht' =>
    obtain ⟨x,hx,rfl⟩ := recover_bit R hn2 ht (hc c (.head _))
    obtain ⟨y,hy,rfl⟩ := recover_bit R hn2 ht' (hc d (by simp))
    obtain ⟨h1,h2⟩ := bits R b e hx hy
    exact ⟨_, _, .cmp p q b e hx hy, rfl, by rw [h1, h2]; rfl⟩
  | @meetJoin c d s t p q ht ht' =>
    obtain ⟨u,hu,rfl,rfl⟩ := recover_plane R hn2 ht (hc c (.head _))
    obtain ⟨v,hv,rfl,rfl⟩ := recover_plane R hn2 ht' (hc d (by simp))
    exact ⟨_, _, .meetJoin p q hu hv, rfl, by rw [lower R hn hu hv, upper R hn hu hv]; rfl⟩
  | @pack c d b e i j p q hij ht ht' =>
    obtain ⟨x,hx,rfl⟩ := recover_bit R hn2 ht (hc c (.head _))
    obtain ⟨y,hy,rfl⟩ := recover_bit R hn2 ht' (hc d (by simp))
    exact ⟨_, _, .pack p q hij b e hx hy, rfl, by rw [packed R hn2 hij]; rfl⟩
  | @split c s i p ht =>
    obtain ⟨u,hu,rfl,rfl⟩ := recover_plane R hn2 ht (hc c (.head _))
    obtain ⟨h1,h2⟩ := split R hn2 hu i
    exact ⟨_, _, .split p i hu, rfl, by rw [h1, h2]; rfl⟩

theorem collect (hn : 2 ≤ n) (h : ∀ v ∈ us, v.Valid) :
    (ops R).collect (us.map ticket) = (us.flatMap Four.Cert.losses).map scalar := by
  unfold Ops.collect
  induction us with
  | nil => rfl
  | cons v us ih =>
    obtain ⟨hv,hu⟩ := List.forall_mem_cons.mp h
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append, slots R hn hv, ih hu]

theorem formulas (hn : 3 ≤ n) : Four.MatrixFormulas (ops R) scalar where
  toScalarMap := scalar_map R
  seed s := by
    have hn2 : 2 ≤ n := by omega
    have h := (Four.Cert.initial_spec hn2 s).1
    rw [initial R hn2]
    exact ⟨support R hn2 h, slots R hn2 h⟩
  bump := by
    intro c hc
    have hn2 : 2 ≤ n := by omega
    obtain ⟨v, hv, rfl⟩ := recover R hn2 hc
    have h := (Four.Cert.correct_spec hn2 hv).1
    rw [charge R hn2 hv]
    exact ⟨support R hn2 h, v, hv, slots R hn2 hv, slots R hn2 h⟩
  relabel := by
    intro f s c hf ht hc
    have hn2 : 2 ≤ n := by omega
    obtain ⟨u,hu,rfl,rfl⟩ := recover_plane R hn2 ht hc
    have h := (Four.Wire.relabel_spec hf hu).1
    rw [relabeled R hf hu]
    exact ⟨plane_support R hn2 h, u, hu, slots_plane R hn2 hu, slots_plane R hn2 h⟩
  formula := by
    intro g cs ds hr hc
    have hn2 : 2 ≤ n := by omega
    obtain ⟨us, vs, h, rfl, rfl⟩ := raw_repr R hn hr hc
    have hv := Four.Raw.valid hn h
    refine ⟨?_, us, vs, h, collect R hn2 (raw_inputs h), collect R hn2 hv⟩
    intro d hd
    obtain ⟨v, hmem, rfl⟩ := List.mem_map.mp hd
    exact support R hn2 (hv v hmem)

theorem slot_laws (hn : 3 ≤ n) : SlotLaws (ops R) := (formulas R hn).slotLaws hn

#print axioms raw_repr
#print axioms formulas
#print axioms slot_laws

end CCV.Spin.Mixed
