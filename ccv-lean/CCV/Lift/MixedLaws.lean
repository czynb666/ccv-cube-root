import CCV.Lift.MixedCompare

namespace CCV.Lift.Mixed

open CCV.Model

variable {N : Nat} {V : Type} (A : Ops N V) (R : V)

structure Ideal (cs ds : List (Ticket N V)) : Prop where
  prod : Products A (A.collect cs) (A.collect ds)
  form : ∀ d ∈ ds, Formed A d

/-- Independent of R and of all arithmetic port values. `fork` is the
four-slot comparison inequality; its outputs are fixed matrix formulas. -/
structure SlotLaws : Prop where
  initial : ∀ u, Formed A (A.initial u) ∧ Small A (A.slots (A.initial u))
  charge : ∀ {c}, Formed A c →
    Formed A (A.charge c) ∧ Paired A (A.slots c) (A.slots (A.charge c))
  perm : ∀ {f : Fin N → Fin N} {u c}, ((List.finRange N).map f).Nodup →
    c.tag = .plane u → Formed A c → Formed A (A.relabel f u c) ∧
      (A.slots (A.relabel f u c)).Perm (A.slots c)
  flip : ∀ {b c}, c.tag = .bit b → Formed A c → Formed A (Ops.flip b c)
  dual : ∀ {u c}, c.tag = .plane u → Formed A c → Ideal A [c] [A.dual u c]
  fork : ∀ {u w m j c d}, Fork u w m j → c.tag = u → d.tag = w →
    Formed A c → Formed A d → Ideal A [c, d] [A.lower m c d, A.upper j c d]
  pack : ∀ {i j b e c d}, i ≠ j → c.tag = .bit b → d.tag = .bit e →
    Formed A c → Formed A d → Ideal A [c, d] [A.packed i j b e c d]
  split : ∀ i {u c}, c.tag = .plane u → Formed A c →
    Ideal A [c] [A.splitLeft i u c, A.splitRight i u c]

def Ops.bitBound (b : Bool) (a x : V) :=
  A.le (if b then A.inv a else a) (A.scale (A.inv R) x)

/-- Only the two compressed inequalities (no hypotheses about arithmetic
rows or old/future values) for one matrix and one pair of certificates. -/
def Ops.directions (u : Val N) (a : V) (c : Ticket N V) :=
  A.bound (A.proj u) (A.inv R) (A.inv a) c.C ∧
  A.bound (A.compl (A.proj u)) (A.multiplier R u) a c.D

structure Laws : Prop extends ComparisonLaws A R where
  atoms : 3 ≤ N
  radius : A.positive R
  scale : A.le A.I R
  slots : SlotLaws A
  bit_neg : ∀ b, A.multiplier R (.bit b) = A.inv R
  bit_proj : ∀ b, A.proj (.bit (!b)) = A.compl (A.proj (.bit b))
  full : ∀ t a c, A.bound A.I t a c ↔ A.le a (A.scale t c)
  empty : ∀ t a, A.bound (A.num 0) t a (A.num 0)
  pos_pd : ∀ {a}, A.positive a → A.PD a
  seed : ∀ u, let a := A.seed u R (A.inv R)
    A.PD a ∧ A.typed u a ∧
    A.compress (A.proj u) (A.inv a) = A.scale (A.inv R) (A.proj u) ∧
    A.compress (A.compl (A.proj u)) a = A.scale (A.inv R) (A.compl (A.proj u))
  relabel : ∀ {f : Fin N → Fin N} {u a c}, ((List.finRange N).map f).Nodup →
    A.PD a → A.directions R (.plane u) a c →
    A.PD (A.perm f a) ∧ A.directions R (.plane (u.permute f)) (A.perm f a) (A.relabel f u c)
  dual : ∀ {u a c}, A.PD a → A.directions R (.plane u) a c →
    let y := A.scale A.sigma (A.hat (A.inv a))
    A.PD y ∧ A.directions R (.plane u.dual) y (A.dual u c)
  pack : ∀ {i j b e a z c d}, i ≠ j → A.positive a → A.positive z →
    A.positive (Ops.loss b c) → A.positive (Ops.loss e d) →
    A.bitBound R b a (Ops.loss b c) → A.bitBound R e z (Ops.loss e d) →
    A.PD (A.pack i j a z) ∧ A.directions R (.plane (Plane.pack i j b e))
      (A.pack i j a z) (A.packed i j b e c d)
  split : ∀ i {u a c}, c.tag = .plane u → Formed A c → A.PD a → A.directions R (.plane u) a c →
    let y := A.inv (A.ellP i (A.inv a))
    let z := A.scale (A.inv A.sigma) (A.ellQ i a)
    A.positive y ∧ A.positive z ∧
    A.bitBound R (Plane.split i u).1 y (A.splitLosses i u c).1 ∧
    A.bitBound R (Plane.split i u).2 z (A.splitLosses i u c).2

variable {A R} {u : Val N} {a : V} {c d : Ticket N V} {b : Bool}

theorem Cert.directions (h : Cert A R u a c) : A.directions R u a c := ⟨h.pos, h.neg⟩

theorem Cert.loss (h : Cert A R (.bit b) a c) : A.positive (Ops.loss b c) := by
  have hs := h.form.shape
  rwa [Ops.shape, h.tag] at hs

theorem Cert.bit (h : Cert A R (.bit b) a c) (l : Laws A R) :
    A.bitBound R b a (Ops.loss b c) := by
  cases b with
  | true => exact (l.full _ _ _).mp h.pos
  | false =>
    have hn := h.neg
    rw [← l.bit_proj, l.bit_neg] at hn
    exact (l.full _ _ _).mp hn

theorem Ideal.step {cs ds : List (Ticket N V)} {g : Gate N} {x}
    (h : Ideal A cs ds) (s : SlotLaws A) (r : Recipe A g cs ds) :
    Step A x g cs (ds.map A.charge) :=
  .paid r h.prod h.form (fun _ hm => (s.charge (h.form _ hm)).2)

theorem SlotLaws.neg (s : SlotLaws A) (ht : c.tag = .bit b) (hf : Formed A c) :
    Ideal A [c] [Ops.flip b c] := by
  refine ⟨?_, ?_⟩
  · simp only [Ops.collect, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      A.slots_flip b c ht]
    refine ⟨rfl, ?_⟩
    intro xs _ lo hi
    rw [Ops.slots_length, ht] at hi
    change xs.length < 1 at hi
    omega
  · simp only [List.forall_mem_singleton]
    exact s.flip ht hf

namespace Laws

theorem of_bit (l : Laws A R) {x : V} (ha : A.positive a)
    (hf : Formed A (A.bitTicket b x)) (hb : A.bitBound R b a x) :
    Cert A R (.bit b) a (A.bitTicket b x) := by
  refine ⟨rfl, hf, l.pos_pd ha, ha, ?_, ?_⟩
  · cases b with
    | true => exact (l.full _ _ _).mpr hb
    | false => exact l.empty _ _
  · rw [← l.bit_proj, l.bit_neg]
    cases b with
    | true => exact l.empty _ _
    | false => exact (l.full _ _ _).mpr hb

theorem initial (l : Laws A R) (u : Val N) :
    Cert A R u (A.seed u R (A.inv R)) (A.initial u) := by
  obtain ⟨pd, ty, hp, hn⟩ := l.seed u
  refine ⟨rfl, (l.slots.initial u).1, pd, ty, ?_, ?_⟩
  · unfold Ops.bound
    rw [hp]
    exact l.refl _
  · unfold Ops.bound
    rw [hn, Ops.initial]
    exact (l.mult_cancel u _).symm ▸ l.refl _

theorem neg (l : Laws A R) (hc : Cert A R (.bit b) a c) :
    Cert A R (.bit (!b)) (A.inv a) (Ops.flip b c) := by
  refine ⟨rfl, l.slots.flip hc.tag hc.form, l.inv_pd hc.pd, l.inv_pos hc.typed, ?_, ?_⟩
  · have hn := hc.neg
    rw [l.bit_neg] at hn
    rw [l.bit_proj, l.inv_inv hc.pd]
    exact hn
  · rw [← l.bit_proj, Bool.not_not, l.bit_neg]
    exact hc.pos

theorem corrected (l : Laws A R) (f : Form N) (ht : f.Fits u) (hc : Cert A R u a c) :
    Cert A R u (A.correct R f a) (A.charge c) :=
  l.charge f ht hc (l.slots.charge hc.form).1

theorem link_out (l : Laws A R) (f : Form N) {v : Nat → Option V}
    {p q : Nat} {z : V} (hp : v p = some a) (hq : v q = some z)
    (ht : f.Fits u) (hc : Cert A R u (A.raw f a z) c) :
    Linked (Cert A R) (some u) ((out f p q).eval (alg A R) v) (some (A.charge c)) := by
  rw [eval_out A R f hp hq]
  exact .present (l.corrected f ht hc)

theorem packed (l : Laws A R) {i j : Fin N} (hij : i ≠ j) {e : Bool} {z : V}
    (hc : Cert A R (.bit b) a c) (hd : Cert A R (.bit e) z d)
    (hf : Formed A (A.packed i j b e c d)) :
    Cert A R (.plane (Plane.pack i j b e)) (A.pack i j a z) (A.packed i j b e c d) := by
  obtain ⟨pd, hp, hn⟩ := l.pack hij hc.typed hd.typed hc.loss hd.loss (hc.bit l) (hd.bit l)
  exact ⟨rfl, hf, pd, trivial, hp, hn⟩

end Laws

#print axioms Laws.of_bit
#print axioms Laws.initial
#print axioms Laws.neg
#print axioms Laws.corrected
#print axioms Laws.packed
#print axioms Laws.link_out

end CCV.Lift.Mixed
