import CCV.Spin.Tickets

namespace CCV.Spin.Mixed

open CCV.Ball CCV.Model CCV.Lift.Mixed

variable {n : Nat} {V : Type} [Space V] (R : Rep n V) {b : Bool} {s : Plane n}
    {u : Four.Wire n} {c : Ticket n (Mat n)}

theorem recover_bit (hn : 2 ≤ n) (ht : c.tag = .bit b) (h : Formed (ops R) c) :
    ∃ x, 0 < x ∧ c = bit b x := by
  rcases c with ⟨t,X,Y⟩
  change t = _ at ht; subst t
  cases b
  · obtain ⟨x, hx, e⟩ := (positive_iff R (A := Y)).mp h.shape
    have f : X = scalar 0 := empty_eq R hn h.pos
    exact ⟨x, hx, by rw [e, f]; rfl⟩
  · obtain ⟨x, hx, e⟩ := (positive_iff R (A := X)).mp h.shape
    have hy : R.Supported (sub (scalar 1) (scalar 1)) Y := h.neg
    rw [compl_one] at hy
    exact ⟨x, hx, by rw [e, empty_eq R hn hy]; rfl⟩

theorem recover_plane (hn : 2 ≤ n) (ht : c.tag = .plane s) (h : Formed (ops R) c) :
    ∃ u : Four.Wire n, u.Valid ∧ c = plane u ∧ s = u.tag := by
  rcases c with ⟨t,X,Y⟩
  change t = _ at ht; subst t
  have hs := h.shape
  cases s with
  | bot =>
    obtain ⟨w, hw, e⟩ := (cone_iff R (A := Y) hn P).mp hs
    have f : X = scalar 0 := empty_eq R hn h.pos
    exact ⟨⟨.empty, .full w⟩, ⟨trivial, hw, rfl⟩, by rw [e, f]; rfl, rfl⟩
  | top =>
    change (ops R).cone (ops R).Q X at hs
    rw [ops_Q, cone_iff R hn] at hs
    obtain ⟨w, hw, e⟩ := hs
    have hy : R.Supported (sub (scalar 1) (scalar 1)) Y := h.neg
    rw [compl_one] at hy
    exact ⟨⟨.full w, .empty⟩, ⟨hw, trivial, rfl⟩, by rw [e, empty_eq R hn hy]; rfl, rfl⟩
  | atom i =>
    obtain ⟨a, d, ha, hd, hX, hY⟩ := hs
    obtain ⟨x, hx, rfl⟩ := (positive_iff R).mp ha
    obtain ⟨y, hy, rfl⟩ := (positive_iff R).mp hd
    rw [ops_Q] at hY
    change X = scl x (P i) at hX
    change Y = scl y (Q i) at hY
    exact ⟨⟨.atom i x, .atom i y⟩, ⟨hx, hy, rfl⟩, by rw [hX, hY]; rfl, rfl⟩

theorem recover (hn : 2 ≤ n) (h : Formed (ops R) c) :
    ∃ v : Four.Cert n, v.Valid ∧ c = ticket v := by
  cases ht : c.tag with
  | bit b =>
    obtain ⟨x, hx, e⟩ := recover_bit R hn ht h
    exact ⟨.bit b x, hx, e⟩
  | plane s =>
    obtain ⟨u, hu, e, _⟩ := recover_plane R hn ht h
    exact ⟨.plane u, hu, e⟩

theorem initial (hn : 2 ≤ n) (s : Val n) :
    (ops R).initial s = ticket (Four.Cert.initial s) := by
  cases s with
  | bit b =>
    change Ticket.mk _ _ (scl (inv (scalar (n := n) 1)).a (sub (scalar 1) ((ops R).proj (.bit b)))) = _
    rw [inv_one, show (scalar (n := n) 1).a = 1 by rfl, scl_one]
    cases b
    · change Ticket.mk (.bit false) (scalar 0) (sub (scalar 1) (scalar 0)) = bit (n := n) false 1
      rw [compl_zero]; rfl
    · change Ticket.mk (.bit true) (scalar 1) (sub (scalar 1) (scalar 1)) = bit (n := n) true 1
      rw [compl_one]; rfl
  | plane s =>
    rw [Ops.initial, Ops.factor, sigma_eq R hn, plane_proj]
    change Ticket.mk (.plane s) (Cone.proj s)
      (scl (inv (scalar (n := n) (Four.sigma n))).a (sub (scalar 1) (Cone.proj s))) =
      plane (Four.Wire.initial s)
    rw [inv_scalar, plane, (Four.Wire.initial_spec hn s).2.1, Cone.initial_C hn, Cone.initial_D hn]
    rfl

theorem charge (hn : 2 ≤ n) {v : Four.Cert n} (h : v.Valid) :
    (ops R).charge (ticket v) = ticket v.correct := by
  cases v with
  | bit b x =>
    rw [Ops.charge, initial R hn]
    cases b
    · change Ticket.mk (.bit false) (add (scalar 0) (scalar 0)) (add (scalar x) (scalar 1)) =
        bit (n := n) false (x+1)
      rw [add_zero, add_scalar]; rfl
    · change Ticket.mk (.bit true) (add (scalar x) (scalar 1)) (add (scalar 0) (scalar 0)) =
        bit (n := n) true (x+1)
      rw [add_zero, add_scalar]; rfl
  | plane w =>
    rw [Ops.charge, initial R hn]
    change Ticket.mk (.plane w.tag) (add (Cone.wireC w) (Cone.wireC (Four.Wire.initial w.tag)))
      (add (Cone.wireD w) (Cone.wireD (Four.Wire.initial w.tag))) = plane w.correct
    rw [plane, Four.Wire.correct_tag, Cone.initial_C hn, Cone.initial_D hn,
      Cone.correct_C hn, Cone.correct_D hn (u := w) h]

theorem relabeled {f : Fin n → Fin n} (hf : ((List.finRange n).map f).Nodup) (h : u.Valid) :
    (ops R).relabel f u.tag (plane u) = plane (u.relabel f) := by
  have hp := (atomTable_nodup_iff f).mp hf
  unfold plane
  rw [(Four.Wire.relabel_spec hf h).2.1, Cone.relabel_C hp, Cone.relabel_D hp]
  rfl

theorem dual (h : u.Valid) : (ops R).dual u.tag (plane u) = plane u.dual := by
  unfold plane
  rw [(Four.Wire.dual_spec h).2.1, Cone.dual_C, Cone.dual_D]
  rfl

theorem lower (hn : 3 ≤ n) {v : Four.Wire n} (hu : u.Valid) (hv : v.Valid) :
    (ops R).lower (.plane (u.tag.meet v.tag)) (plane u) (plane v) = plane (u.lower v) := by
  unfold plane
  rw [Ops.lower, plane_proj, (Four.Wire.fork_tags u v).1,
    Cone.lower_C (by omega : 2 ≤ n), Cone.lower_D hn hu hv]
  rfl

theorem upper (hn : 3 ≤ n) {v : Four.Wire n} (hu : u.Valid) (hv : v.Valid) :
    (ops R).upper (.plane (u.tag.join v.tag)) (plane u) (plane v) = plane (u.upper v) := by
  unfold plane
  rw [Ops.upper, plane_proj, (Four.Wire.fork_tags u v).2,
    Cone.upper_C hn hu hv, Cone.upper_D (by omega : 2 ≤ n) hu hv]
  rfl

#print axioms recover
#print axioms initial
#print axioms charge
#print axioms relabeled
#print axioms dual
#print axioms lower
#print axioms upper

end CCV.Spin.Mixed
