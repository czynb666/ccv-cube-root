import CCV.Defect.Basic

namespace CCV.Defect

variable {e f x y z a b c p : Rat}

theorem E.refl (x : Rat) : E 0 x x := by
  unfold E
  grind

theorem E.symm (h : E e x y) : E e y x := ⟨h.2, h.1⟩

theorem E.nonneg (h : E e x y) (hx : 0 < x) (hy : 0 < y) : 0 ≤ e := by
  apply Rat.le_of_mul_le_mul_right _ (show 0 < x + y by grind)
  unfold E at h
  grind

theorem E.mono (h : E e x y) (hx : 0 < x) (hy : 0 < y) (hef : e ≤ f) : E f x y := by
  have hfe : 1 - f ≤ 1 - e := by grind
  exact ⟨Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hfe (Rat.le_of_lt hx)) h.1,
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hfe (Rat.le_of_lt hy)) h.2⟩

-- The product slack is e*f*x. For f > 1 the desired lower bound is nonpositive.
private theorem chain_le (h : (1 - e) * x ≤ y) (k : (1 - f) * y ≤ z)
    (hx : 0 < x) (hz : 0 < z) (he : 0 ≤ e) (hf : 0 ≤ f) : (1 - (e + f)) * x ≤ z := by
  by_cases hf1 : 0 ≤ 1 - f
  · have step := Rat.mul_le_mul_of_nonneg_left h hf1
    have slack := Rat.mul_nonneg (Rat.mul_nonneg he hf) (Rat.le_of_lt hx)
    grind
  · have gap := Rat.mul_nonneg (show 0 ≤ e + f - 1 by grind) (Rat.le_of_lt hx)
    grind

theorem E.trans (h : E e x y) (k : E f y z) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    E (e + f) x z := by
  have he := h.nonneg hx hy
  have hf := k.nonneg hy hz
  refine ⟨chain_le h.1 k.1 hx hz he hf, ?_⟩
  rw [Rat.add_comm e f]
  exact chain_le k.2 h.2 hz hx hf he

theorem E.mul_right (h : E e x y) (hc : 0 < c) : E e (x * c) (y * c) := by
  unfold E
  rw [← Rat.mul_assoc, ← Rat.mul_assoc]
  exact ⟨Rat.mul_le_mul_of_nonneg_right h.1 (Rat.le_of_lt hc),
    Rat.mul_le_mul_of_nonneg_right h.2 (Rat.le_of_lt hc)⟩

theorem E.mul_left (h : E e x y) (hc : 0 < c) : E e (c * x) (c * y) := by
  rw [Rat.mul_comm c x, Rat.mul_comm c y]
  exact h.mul_right hc

theorem E.mul (h : E e x y) (k : E f a b) (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < a) (hb : 0 < b) : E (e + f) (x * a) (y * b) :=
  (h.mul_right ha).trans (k.mul_left hy) (Rat.mul_pos hx ha) (Rat.mul_pos hy ha)
    (Rat.mul_pos hy hb)

theorem E.inv (h : E e x y) (hx : 0 < x) (hy : 0 < y) : E e x⁻¹ y⁻¹ := by
  have k := h.symm.mul_right (Rat.mul_pos (Rat.inv_pos.mpr hx) (Rat.inv_pos.mpr hy))
  rw [← Rat.mul_assoc x, Rat.mul_inv_cancel x (Rat.ne_of_gt hx), Rat.one_mul,
    Rat.mul_comm x⁻¹ y⁻¹, ← Rat.mul_assoc y, Rat.mul_inv_cancel y (Rat.ne_of_gt hy),
    Rat.one_mul] at k
  exact k

theorem E.one_div (h : E e x y) (hx : 0 < x) (hy : 0 < y) : E e (1 / x) (1 / y) := by
  simpa only [Rat.div_def, Rat.one_mul] using h.inv hx hy

theorem E.ratio (h : E e x y) (hy : 0 < y) : E e (x / y) 1 := by
  simpa only [Rat.div_def, Rat.mul_inv_cancel y (Rat.ne_of_gt hy)] using
    h.mul_right (Rat.inv_pos.mpr hy)

theorem mix_mono (hp : 0 ≤ p) (hp1 : p ≤ 1) (h : x ≤ y) (k : a ≤ b) :
    mix p x a ≤ mix p y b := by
  have hc : 0 ≤ 1 - p := by grind
  exact Rat.le_trans (Rat.add_le_add_right.mpr (Rat.mul_le_mul_of_nonneg_left h hp))
    (Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_left k hc))

theorem le_mix (hp : 0 ≤ p) (hp1 : p ≤ 1) (hx : c ≤ x) (hy : c ≤ y) : c ≤ mix p x y := by
  have h := mix_mono hp hp1 hx hy
  rwa [show mix p c c = c by unfold mix; grind] at h

private theorem scale_mix (c p x y : Rat) : c * mix p x y = mix p (c * x) (c * y) := by
  unfold mix
  grind

theorem E.mix (h : E e x y) (k : E e a b) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    E e (mix p x a) (mix p y b) := by
  unfold E
  rw [scale_mix, scale_mix]
  exact ⟨mix_mono hp hp1 h.1 k.1, mix_mono hp hp1 h.2 k.2⟩

#print axioms E.refl
#print axioms E.symm
#print axioms E.nonneg
#print axioms E.mono
#print axioms E.trans
#print axioms E.mul_right
#print axioms E.mul_left
#print axioms E.mul
#print axioms E.inv
#print axioms E.one_div
#print axioms E.ratio
#print axioms mix_mono
#print axioms le_mix
#print axioms E.mix

end CCV.Defect
