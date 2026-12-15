import CCV.Defect.ErrorCore

namespace CCV.Defect

variable {e f u x y z a b c p q t : Rat}

theorem Near.symm (h : Near e x y) : Near e y x := ⟨h.2, h.1⟩

theorem Near.trans (h : Near e x y) (k : Near f y z) : Near (e + f) x z := by
  unfold Near at *
  grind

theorem Near.toE_of_scale (h : Near e x y) (hx : 1 ≤ c * x) (hy : 1 ≤ c * y) :
    E (c * e) x y := by
  unfold Near at h
  have he : 0 ≤ e := by grind
  have hxe := Rat.mul_le_mul_of_nonneg_left hx he
  have hye := Rat.mul_le_mul_of_nonneg_left hy he
  unfold E
  grind

private theorem twice_ge_one (hx : 1 / 2 ≤ x) : 1 ≤ 2 * x := by
  have h := Rat.mul_le_mul_of_nonneg_left hx (by decide : (0 : Rat) ≤ 2)
  rwa [show (2 : Rat) * (1 / 2) = 1 by decide +kernel] at h

theorem Near.toE (h : Near e x y) (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y) : E (2 * e) x y :=
  h.toE_of_scale (twice_ge_one hx) (twice_ge_one hy)

theorem Near.toE8 (h : Near (4 * u) x y) (hx : 1 / 2 ≤ x) (hy : 8 / 9 ≤ y) :
    E (8 * u) x y := by
  have k := h.toE hx (Rat.le_trans (by decide +kernel) hy)
  rwa [show 2 * (4 * u) = 8 * u by grind] at k

private theorem mix_shift (p x y e : Rat) : mix p (x + e) (y + e) = mix p x y + e := by
  unfold mix
  grind

theorem Near.mix (h : Near e x y) (k : Near e a b) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    Near e (mix p x a) (mix p y b) := by
  unfold Near
  rw [← mix_shift, ← mix_shift]
  exact ⟨mix_mono hp hp1 h.1 k.1, mix_mono hp hp1 h.2 k.2⟩

/-- The cost of moving the weight from q to p only depends on the spread of a,b. -/
theorem mix_near_weight (hab : Near 1 a b) (hqp : q ≤ p) (hpq : p ≤ q + u) :
    Near u (mix q a b) (mix p a b) := by
  have hd : 0 ≤ p - q := by grind
  have h₁ := Rat.mul_le_mul_of_nonneg_left hab.1 hd
  have h₂ := Rat.mul_le_mul_of_nonneg_left hab.2 hd
  unfold Near mix
  grind

/-- First compare with the rounded row, then change only the weight, then both parents. -/
theorem mix_near9 (hv : Near (4 * u) t (mix q a b))
    (ha : Near (4 * u) x a) (hb : Near (4 * u) y b)
    (ha0 : 8 / 9 ≤ a) (ha1 : a ≤ 9 / 8) (hb0 : 8 / 9 ≤ b) (hb1 : b ≤ 9 / 8)
    (hq : 0 ≤ q) (hqp : q ≤ p) (hp1 : p ≤ 1) (hpq : p ≤ q + u) :
    Near (9 * u) t (mix p x y) := by
  have spread : Near 1 a b := by
    have width : (9 / 8 : Rat) ≤ 8 / 9 + 1 := by decide +kernel
    unfold Near
    grind
  have weights := mix_near_weight spread hqp hpq
  have parents := ha.mix hb (Rat.le_trans hq hqp) hp1
  have h := (hv.trans weights).trans parents.symm
  rwa [show 4 * u + u + 4 * u = 9 * u by grind] at h

theorem mix_E18 (hv : Near (4 * u) t (mix q a b))
    (ha : Near (4 * u) x a) (hb : Near (4 * u) y b)
    (ht : 1 / 2 ≤ t) (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y)
    (ha0 : 8 / 9 ≤ a) (ha1 : a ≤ 9 / 8) (hb0 : 8 / 9 ≤ b) (hb1 : b ≤ 9 / 8)
    (hq : 0 ≤ q) (hqp : q ≤ p) (hp1 : p ≤ 1) (hpq : p ≤ q + u) :
    E (18 * u) t (mix p x y) := by
  have h := mix_near9 hv ha hb ha0 ha1 hb0 hb1 hq hqp hp1 hpq
  have k := h.toE ht (le_mix (Rat.le_trans hq hqp) hp1 hx hy)
  rwa [show 2 * (9 * u) = 18 * u by grind] at k

#print axioms Near.symm
#print axioms Near.trans
#print axioms Near.toE_of_scale
#print axioms Near.toE
#print axioms Near.toE8
#print axioms Near.mix
#print axioms mix_near_weight
#print axioms mix_near9
#print axioms mix_E18

end CCV.Defect
