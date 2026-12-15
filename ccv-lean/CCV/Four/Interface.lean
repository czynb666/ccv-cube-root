import CCV.Four.Rules

namespace CCV.Four

open CCV.Lift CCV.Model

variable {n : Nat} {V : Type} {A : Mixed.Ops n V} {e : Rat → V}

/-- The matrix part of `Formed`, without positivity of the computed slots. -/
structure Support (A : Mixed.Ops n V) (c : Mixed.Ticket n V) : Prop where
  pos : A.onSupport (A.proj c.tag) c.C
  neg : A.onSupport (A.compl (A.proj c.tag)) c.D
  shape : A.shape c

theorem Support.formed {c : Mixed.Ticket n V} (h : Support A c)
    (p : ∀ y ∈ A.slots c, A.positive y) : Mixed.Formed A c := ⟨h.pos, h.neg, h.shape, p⟩

/-- Matrix-to-weight interface. The required list identities are in wire
order, for the fixed scalar formulas, not up to sorting. No product bounds,
slot increments, superadditivity or peak estimates occur in these fields. -/
structure MatrixFormulas (A : Mixed.Ops n V) (e : Rat → V) : Prop extends ScalarMap A e where
  seed : ∀ u, Support A (A.initial u) ∧ A.slots (A.initial u) = (Cert.initial u).losses.map e
  bump : ∀ {c}, Mixed.Formed A c → Support A (A.charge c) ∧
    ∃ u : Cert n, u.Valid ∧ A.slots c = u.losses.map e ∧ A.slots (A.charge c) = u.correct.losses.map e
  relabel : ∀ {f : Fin n → Fin n} {u c}, ((List.finRange n).map f).Nodup →
    c.tag = Val.plane u → Mixed.Formed A c → Support A (A.relabel f u c) ∧
    ∃ w : Wire n, w.Valid ∧ A.slots c = w.losses.map e ∧
      A.slots (A.relabel f u c) = (w.relabel f).losses.map e
  formula : ∀ {g cs ds}, Mixed.Recipe A g cs ds → (∀ c ∈ cs, Mixed.Formed A c) →
    (∀ d ∈ ds, Support A d) ∧ ∃ us vs, Raw g us vs ∧
      A.collect cs = (us.flatMap Cert.losses).map e ∧ A.collect ds = (vs.flatMap Cert.losses).map e

namespace MatrixFormulas

theorem ideal (s : MatrixFormulas A e) (hn : 3 ≤ n) {g cs ds}
    (r : Mixed.Recipe A g cs ds) (input : ∀ c ∈ cs, Mixed.Formed A c) : Mixed.Ideal A cs ds := by
  obtain ⟨support, us, vs, h, hi, ho⟩ := s.formula r input
  have laws := Raw.conserved hn h
  have positive := s.toScalarMap.map_pos laws.output_pos
  rw [← ho] at positive
  apply s.toScalarMap.ideal laws hi ho
  intro d hd
  apply (support d hd).formed
  intro z hz
  exact positive z (List.mem_flatMap.mpr ⟨d, hd, hz⟩)

private theorem singleton {c : Mixed.Ticket n V} (hc : Mixed.Formed A c) :
    ∀ a ∈ [c], Mixed.Formed A a := List.forall_mem_singleton.mpr hc

private theorem pair {c d : Mixed.Ticket n V} (hc : Mixed.Formed A c) (hd : Mixed.Formed A d) :
    ∀ a ∈ [c,d], Mixed.Formed A a := List.forall_mem_cons.mpr ⟨hc, singleton hd⟩

theorem slotLaws (s : MatrixFormulas A e) (hn : 3 ≤ n) : Mixed.SlotLaws A where
  initial u := by
    obtain ⟨h, he⟩ := s.seed u
    obtain ⟨hu, _, k⟩ := Cert.initial_spec (by omega) u
    have hp := Cert.positive hu
    exact ⟨h.formed (by rw [he]; exact s.toScalarMap.map_pos hp),
      by rw [he]; exact s.toScalarMap.small hp k⟩
  charge hc := by
    obtain ⟨h, u, hu, hi, ho⟩ := s.bump hc
    have g := (Cert.correct_spec (by omega) hu).2
    exact ⟨h.formed (by rw [ho]; exact s.toScalarMap.map_pos g.output_pos),
      by rw [hi, ho]; exact s.toScalarMap.paired g⟩
  perm hf ht hc := by
    obtain ⟨h, w, hw, hi, ho⟩ := s.relabel hf ht hc
    rw [(Wire.relabel_spec hf hw).2.2, ← hi] at ho
    exact ⟨h.formed (by rw [ho]; exact hc.positive), by rw [ho]⟩
  flip ht hc := by
    have h := s.ideal hn (.neg 0 ht) (singleton hc)
    exact h.form _ (.head _)
  dual ht hc := s.ideal hn (.dual 0 ht) (singleton hc)
  fork f ht hu hc hd := by
    cases f with
    | bit => exact s.ideal hn (.cmp 0 1 ht hu) (pair hc hd)
    | plane => exact s.ideal hn (.meetJoin 0 1 ht hu) (pair hc hd)
  pack hij ht hu hc hd := s.ideal hn (.pack 0 1 hij ht hu) (pair hc hd)
  split i := by
    intro u c ht hc
    exact s.ideal hn (.split i 0 ht) (singleton hc)

#print axioms ideal
#print axioms slotLaws

end MatrixFormulas

end CCV.Four
