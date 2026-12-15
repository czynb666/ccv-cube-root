import CCV.Lift.MixedOrder

namespace CCV.Lift.Mixed

open CCV.Model

variable {N : Nat} {V : Type} {A : Ops N V} {R : V}

def Below : Val N → Val N → Prop
  | .bit b, .bit e => b ≤ e
  | .plane u, .plane w => u ≤ w
  | _, _ => False

inductive Fork : Val N → Val N → Val N → Val N → Prop where
  | bit (b e) : Fork (.bit b) (.bit e) (.bit (b && e)) (.bit (b || e))
  | plane (u w) : Fork (.plane u) (.plane w) (.plane (u.meet w)) (.plane (u.join w))

theorem Fork.bounds {u w m j : Val N} (f : Fork u w m j) :
    Below m u ∧ Below m w ∧ Below u j ∧ Below w j := by
  cases f with
  | bit b e => cases b <;> cases e <;> simp [Below]
  | plane u w => exact ⟨Plane.meet_le_left u w, Plane.meet_le_right u w,
      Plane.le_join_left u w, Plane.le_join_right u w⟩

def Ops.inner (A : Ops N V) (s w : V) := ∀ a, A.compress s (A.compress w a) = A.compress s a

structure ComparisonLaws (A : Ops N V) (R : V) : Prop extends OrderLaws A R where
  nested : ∀ {u w}, Below u w → A.inner (A.proj u) (A.proj w)
  nested_compl : ∀ {u w}, Below u w → A.inner (A.compl (A.proj w)) (A.compl (A.proj u))
  uncompress : ∀ {s q a c}, A.PD a → A.positive q → A.onSupport s c →
    (A.bound s q (A.inv a) c ↔ A.le (A.scale (A.inv q) (A.pinv c)) a)
  pinv_sum : ∀ {s t c d}, A.onSupport s c → A.onSupport t d →
    A.pinv (A.parallel c d) = A.add (A.pinv c) (A.pinv d)

namespace ComparisonLaws

theorem narrow (h : ComparisonLaws A R) {s w q a c : V} (hw : A.inner w s)
    (hq : A.positive q) (hc : A.bound s q a c) : A.bound w q a (A.compress w c) := by
  have hp := h.compress_mono w hc
  rwa [hw, h.compress_scale hq] at hp

theorem intersection (h : ComparisonLaws A R) {s t w q a b c d : V}
    (hw : A.inner w s) (hw' : A.inner w t) (hq : A.positive q)
    (hc : A.bound s q a c) (hd : A.bound t q b d) :
    A.bound w q (A.add a b) (A.compress w (A.add c d)) := by
  unfold Ops.bound
  rw [h.compress_add, h.compress_add, h.scale_add hq]
  exact h.add_mono (h.narrow hw hq hc) (h.narrow hw' hq hd)

theorem span (h : ComparisonLaws A R) {s t v q a b c d : V} (hq : A.positive q)
    (ha : A.PD a) (hb : A.PD b) (hs : A.onSupport s c) (ht : A.onSupport t d)
    (hv : A.onSupport v (A.parallel c d))
    (hc : A.bound s q (A.inv a) c) (hd : A.bound t q (A.inv b) d) :
    A.bound v q (A.inv (A.add a b)) (A.parallel c d) := by
  rw [h.uncompress (h.add_pd ha hb) hq hv, h.pinv_sum hs ht, h.scale_add (h.inv_pos hq)]
  exact h.add_mono ((h.uncompress ha hq hs).mp hc) ((h.uncompress hb hq ht).mp hd)

/-- One argument handles both sorts of comparison. In the negative direction
the two output supports exchange their roles. -/
theorem both (h : ComparisonLaws A R) {u w m j : Val N} (f : Fork u w m j)
    {a b : V} {c d : Ticket N V} (hc : Cert A R u a c) (hd : Cert A R w b d)
    (hm : Formed A (A.lower m c d)) (hj : Formed A (A.upper j c d)) :
    Cert A R m (A.raw .meet a b) (A.lower m c d) ∧
    Cert A R j (A.raw .join a b) (A.upper j c d) := by
  obtain ⟨mlu, mlw, uj, wj⟩ := f.bounds
  have nu := hc.neg
  have nw := hd.neg
  have fw : A.multiplier R w = A.multiplier R u := by cases f <;> rfl
  have fm : A.multiplier R m = A.multiplier R u := by cases f <;> rfl
  have fj : A.multiplier R j = A.multiplier R u := by cases f <;> rfl
  rw [fw] at nw
  have pc := hc.form.pos
  have pd := hd.form.pos
  have nc := hc.form.neg
  have nd := hd.form.neg
  rw [hc.tag] at pc nc
  rw [hd.tag] at pd nd
  have ha := h.inv_pd hc.pd
  have hb := h.inv_pd hd.pd
  have hi := h.add_pd ha hb
  refine ⟨⟨rfl, hm, h.inv_pd hi, ?_, ?_, ?_⟩, ⟨rfl, hj, h.add_pd hc.pd hd.pd, ?_, ?_, ?_⟩⟩
  · cases f with
    | plane => trivial
    | bit => exact h.inv_pos (h.add_pos (h.inv_pos hc.typed) (h.inv_pos hd.typed))
  · rw [Ops.raw, h.inv_inv hi]
    exact h.intersection (h.nested mlu) (h.nested mlw) h.low_pos hc.pos hd.pos
  · rw [fm]
    apply h.span (h.mult_pos u) ha hb nc nd hm.neg
    · rwa [h.inv_inv hc.pd]
    · rwa [h.inv_inv hd.pd]
  · cases f with
    | plane => trivial
    | bit => exact h.add_pos hc.typed hd.typed
  · exact h.span h.low_pos hc.pd hd.pd pc pd hj.pos hc.pos hd.pos
  · rw [fj]
    exact h.intersection (h.nested_compl uj) (h.nested_compl wj) (h.mult_pos u) nu nw

end ComparisonLaws

#print axioms ComparisonLaws.intersection
#print axioms ComparisonLaws.span
#print axioms ComparisonLaws.both

end CCV.Lift.Mixed
