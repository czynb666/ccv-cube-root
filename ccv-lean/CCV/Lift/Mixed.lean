import CCV.Lift.MixedLaws

namespace CCV.Lift.Mixed

open CCV.Model

variable {N : Nat} {V : Type}

/-- Only the input witnesses at the declared addresses are used. The two
outputs of a comparison or split share a single ideal slot calculation. -/
theorem local_rule (x : Nat → Bool) {A : Ops N V} {R : V} (h : Laws A R) :
    Local (mixed N x) (emit x) (alg A R) (Cert A R) (Step A x) := by
  intro g w z hz v ds get
  change g.eval x w = some z at hz
  cases g with
  | pad =>
    cases hz
    exact ⟨(none, none), .absent, .absent, .pad⟩
  | input i =>
    cases hz
    exact ⟨(some (A.initial (.bit (x i))), none), .present (h.initial _), .absent,
      .source (.input i) (h.slots.initial _).2⟩
  | const b =>
    cases hz
    exact ⟨(some (A.initial (.bit b)), none), .present (h.initial _), .absent,
      .source (.const b) (h.slots.initial _).2⟩
  | load u =>
    cases hz
    exact ⟨(some (A.initial (.plane u)), none), .present (h.initial _), .absent,
      .source (.load u) (h.slots.initial _).2⟩
  | drop p =>
    obtain ⟨u, a, c, hp, _, hd, _⟩ := get p (.head _)
    rw [Gate.eval, hp] at hz
    cases hz
    refine ⟨(none, none), .absent, .absent, ?_⟩
    change Step A x _ ([p].filterMap ds) []
    rw [List.filterMap_cons, hd]
    exact .drop p c
  | copy p =>
    obtain ⟨u, a, c, hp, hv, hd, hc⟩ := get p (.head _)
    rw [Gate.eval, hp] at hz
    cases hz
    refine ⟨(some c, none), ?_, .absent, ?_⟩
    · change Linked _ _ (v p) _
      rw [hv]
      exact .present hc
    · change Step A x _ ([p].filterMap ds) _
      rw [List.filterMap_cons, hd]
      exact .copy p c
  | neg p =>
    obtain ⟨u, a, c, hp, hv, hd, hc⟩ := get p (.head _)
    rw [Gate.eval, hp] at hz
    rcases u with b | u <;> cases hz
    refine ⟨(some (A.charge (Ops.flip b c)), none),
      h.link_out .neg hv hv trivial (h.neg hc), .absent, ?_⟩
    change Step A x _ ([p].filterMap ds) _
    rw [List.filterMap_cons, hd]
    exact (h.slots.neg hc.tag hc.form).step h.slots (.neg p hc.tag)
  | dual p =>
    obtain ⟨u, a, c, hp, hv, hd, hc⟩ := get p (.head _)
    rw [Gate.eval, hp] at hz
    rcases u with b | u <;> cases hz
    have hi := h.slots.dual hc.tag hc.form
    obtain ⟨pd, pos, neg⟩ := h.dual hc.pd hc.directions
    have raw : Cert A R (.plane u.dual) (A.raw .dual a a) (A.dual u c) :=
      ⟨rfl, hi.form _ (.head _), pd, trivial, pos, neg⟩
    refine ⟨(some (A.charge (A.dual u c)), none), h.link_out .dual hv hv trivial raw, .absent, ?_⟩
    change Step A x _ ([p].filterMap ds) _
    rw [List.filterMap_cons, hd]
    exact hi.step h.slots (.dual p hc.tag)
  | perm f p =>
    obtain ⟨u, a, c, hp, hv, hd, hc⟩ := get p (.head _)
    rw [Gate.eval, hp] at hz
    split at hz
    · rename_i ok
      rcases u with b | u <;> cases hz
      obtain ⟨hf, hs⟩ := h.slots.perm ok hc.tag hc.form
      obtain ⟨pd, pos, neg⟩ := h.relabel ok hc.pd hc.directions
      refine ⟨(some (A.relabel f u c), none), ?_, .absent, ?_⟩
      · change Linked _ _ ((v p).map (A.perm f)) _
        rw [hv]
        exact .present ⟨rfl, hf, pd, trivial, pos, neg⟩
      · change Step A x _ ([p].filterMap ds) _
        rw [List.filterMap_cons, hd]
        exact .perm f p ok hc.tag hs
    · contradiction
  | cmp p q =>
    obtain ⟨u, a, c, hp, hv, hd, hc⟩ := get p (.head _)
    obtain ⟨w', t, d, hq, hw, he, hk⟩ := get q (.tail _ (.head _))
    rw [Gate.eval, hp, hq] at hz
    rcases u with b | u <;> rcases w' with e | w' <;> cases hz
    have hi := h.slots.fork (.bit b e) hc.tag hk.tag hc.form hk.form
    obtain ⟨hl, hr⟩ := h.both (.bit b e) hc hk (hi.form _ (.head _)) (hi.form _ (.tail _ (.head _)))
    refine ⟨(some (A.charge (A.lower (.bit (b && e)) c d)),
      some (A.charge (A.upper (.bit (b || e)) c d))),
      h.link_out .meet hv hw trivial hl, h.link_out .join hv hw trivial hr, ?_⟩
    change Step A x _ ([p, q].filterMap ds) _
    simp only [List.filterMap_cons, hd, he]
    exact hi.step h.slots (.cmp p q hc.tag hk.tag)
  | meetJoin p q =>
    obtain ⟨u, a, c, hp, hv, hd, hc⟩ := get p (.head _)
    obtain ⟨w', t, d, hq, hw, he, hk⟩ := get q (.tail _ (.head _))
    rw [Gate.eval, hp, hq] at hz
    rcases u with b | u <;> rcases w' with e | w' <;> cases hz
    have hi := h.slots.fork (.plane u w') hc.tag hk.tag hc.form hk.form
    obtain ⟨hl, hr⟩ := h.both (.plane u w') hc hk (hi.form _ (.head _)) (hi.form _ (.tail _ (.head _)))
    refine ⟨(some (A.charge (A.lower (.plane (u.meet w')) c d)),
      some (A.charge (A.upper (.plane (u.join w')) c d))),
      h.link_out .meet hv hw trivial hl, h.link_out .join hv hw trivial hr, ?_⟩
    change Step A x _ ([p, q].filterMap ds) _
    simp only [List.filterMap_cons, hd, he]
    exact hi.step h.slots (.meetJoin p q hc.tag hk.tag)
  | pack i j p q =>
    obtain ⟨u, a, c, hp, hv, hd, hc⟩ := get p (.head _)
    obtain ⟨w', t, d, hq, hw, he, hk⟩ := get q (.tail _ (.head _))
    rw [Gate.eval, hp, hq] at hz
    split at hz
    · rename_i hij
      rcases u with b | u <;> rcases w' with e | w' <;> cases hz
      have hi := h.slots.pack hij hc.tag hk.tag hc.form hk.form
      have raw := h.packed hij hc hk (hi.form _ (.head _))
      refine ⟨(some (A.charge (A.packed i j b e c d)), none),
        h.link_out (.pack i j) hv hw trivial raw, .absent, ?_⟩
      change Step A x _ ([p, q].filterMap ds) _
      simp only [List.filterMap_cons, hd, he]
      exact hi.step h.slots (.pack p q hij hc.tag hk.tag)
    · contradiction
  | split i p =>
    obtain ⟨u, a, c, hp, hv, hd, hc⟩ := get p (.head _)
    rw [Gate.eval, hp] at hz
    rcases u with b | u <;> cases hz
    have hi := h.slots.split i hc.tag hc.form
    obtain ⟨pl, pr, bl, br⟩ := h.split i hc.tag hc.form hc.pd hc.directions
    have hl := h.of_bit pl (hi.form _ (.head _)) bl
    have hr := h.of_bit pr (hi.form _ (.tail _ (.head _))) br
    refine ⟨(some (A.charge (A.splitLeft i u c)), some (A.charge (A.splitRight i u c))),
      h.link_out (.splitP i) hv hv trivial hl, h.link_out (.splitQ i) hv hv trivial hr, ?_⟩
    change Step A x _ ([p].filterMap ds) _
    rw [List.filterMap_cons, hd]
    exact hi.step h.slots (.split i p hc.tag)

#print axioms local_rule

end CCV.Lift.Mixed
