import CCV.Lift.MixedStep

namespace CCV.Lift.Mixed

open CCV.Model

variable {N : Nat} {V : Type} (A : Ops N V) (R : V)

def Ops.PD (a : V) := A.onSupport A.I a
def Ops.projector (s : V) := A.compress s A.I = s

def Form.Fits : Form N → Val N → Prop
  | .meet, _ | .join, _ => True
  | .neg, .bit _ | .splitP _, .bit _ | .splitQ _, .bit _ => True
  | .dual, .plane _ | .pack .., .plane _ => True
  | _, _ => False

/-- Matrix facts used in the order argument. No network, gate, or store
appears in these assumptions. -/
structure OrderLaws : Prop where
  refl : ∀ a, A.le a a
  trans : ∀ {a b c}, A.le a b → A.le b c → A.le a c
  add_mono : ∀ {a b c d}, A.le a b → A.le c d → A.le (A.add a c) (A.add b d)
  add_zero : ∀ a, A.add a (A.num 0) = a
  scale_add : ∀ {t}, A.positive t → ∀ a b,
    A.scale t (A.add a b) = A.add (A.scale t a) (A.scale t b)
  inv_pos : ∀ {t}, A.positive t → A.positive (A.inv t)
  add_pos : ∀ {a b}, A.positive a → A.positive b → A.positive (A.add a b)
  inv_pd : ∀ {a}, A.PD a → A.PD (A.inv a)
  inv_inv : ∀ {a}, A.PD a → A.inv (A.inv a) = a
  reverse : ∀ {a b}, A.PD a → A.PD b → A.le a b → A.le (A.inv b) (A.inv a)
  add_nonneg : ∀ {a b}, A.PD a → A.le (A.num 0) b → A.PD (A.add a b)
  pd_nonneg : ∀ {a}, A.PD a → A.le (A.num 0) a
  compress_add : ∀ s a b,
    A.compress s (A.add a b) = A.add (A.compress s a) (A.compress s b)
  compress_scale : ∀ {t}, A.positive t → ∀ s a,
    A.compress s (A.scale t a) = A.scale t (A.compress s a)
  compress_mono : ∀ s {a b}, A.le a b → A.le (A.compress s a) (A.compress s b)
  proj_pos : ∀ u, A.projector (A.proj u)
  proj_neg : ∀ u, A.projector (A.compl (A.proj u))
  low_pd : A.PD (A.inv R)
  low_pos : A.positive (A.inv R)
  mult_pos : ∀ u, A.positive (A.multiplier R u)
  mult_cancel : ∀ u s, A.scale (A.multiplier R u) (A.scale (A.inv (A.factor u)) s) =
    A.scale (A.inv R) s
  lc_range : ∀ f, A.le (A.num 0) (A.scale (A.inv R) (A.lc f)) ∧
    A.le (A.scale (A.inv R) (A.lc f)) (A.inv R)
  lc_bit : ∀ {f : Form N} {b}, f.Fits (.bit b) → A.positive (A.scale (A.inv R) (A.lc f))

variable {A R}

namespace OrderLaws

theorem add_pd (h : OrderLaws A R) {a b : V} (pa : A.PD a) (pb : A.PD b) :
    A.PD (A.add a b) := h.add_nonneg pa (h.pd_nonneg pb)

theorem grow (h : OrderLaws A R) {a b : V} (hb : A.le (A.num 0) b) : A.le a (A.add a b) := by
  have hm := h.add_mono (h.refl a) hb
  rwa [h.add_zero] at hm

theorem correction (h : OrderLaws A R) (f : Form N) {a : V} (ha : A.PD a) :
    A.PD (A.correct R f a) ∧ A.le (A.correct R f a) (A.add a (A.inv R)) ∧
      A.le (A.inv (A.correct R f a)) (A.add (A.inv a) (A.inv R)) := by
  obtain ⟨hl, hu⟩ := h.lc_range f
  have hb := h.add_pd ha h.low_pd
  have hc := h.inv_pd hb
  have hd := h.add_nonneg hc hl
  unfold Ops.correct
  refine ⟨h.inv_pd hd, ?_, ?_⟩
  · have hm := h.reverse hc hd (h.grow hl)
    rwa [h.inv_inv hb] at hm
  · rw [h.inv_inv hd]
    exact h.add_mono (h.reverse ha hb (h.grow (h.pd_nonneg h.low_pd))) hu

theorem shift (h : OrderLaws A R) {s t a b c d : V}
    (hs : A.projector s) (ht : A.positive t) (hc : A.bound s t a c)
    (hb : A.le b (A.add a (A.inv R))) (hd : A.scale t d = A.scale (A.inv R) s) :
    A.bound s t b (A.add c d) := by
  have hi : A.compress s (A.inv R) = A.scale (A.inv R) s := by
    exact (congrArg (A.compress s) h.low_pos.1.symm).trans
      ((h.compress_scale h.low_pos s A.I).trans (congrArg (A.scale (A.inv R)) hs))
  apply h.trans (h.compress_mono s hb)
  rw [h.compress_add, hi, h.scale_add ht, hd]
  exact h.add_mono hc (h.refl _)

theorem charge (h : OrderLaws A R) (f : Form N) {u : Val N} {a : V} {c : Ticket N V}
    (fit : f.Fits u)
    (hc : Cert A R u a c) (hf : Formed A (A.charge c)) :
    Cert A R u (A.correct R f a) (A.charge c) := by
  obtain ⟨hp, hb, hi⟩ := h.correction f hc.pd
  refine ⟨hc.tag, hf, hp, ?_, ?_, ?_⟩
  · cases u with
    | plane => trivial
    | bit => exact h.inv_pos (h.add_pos (h.inv_pos (h.add_pos hc.typed h.low_pos)) (h.lc_bit fit))
  · apply h.shift (h.proj_pos u) h.low_pos hc.pos hi
    rw [hc.tag]; rfl
  · apply h.shift (h.proj_neg u) (h.mult_pos u) hc.neg hb
    rw [hc.tag]
    exact h.mult_cancel u _

end OrderLaws

#print axioms OrderLaws.correction
#print axioms OrderLaws.charge

end CCV.Lift.Mixed
