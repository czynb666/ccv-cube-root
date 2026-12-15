import CCV.Ball.Order

namespace CCV.Ball

/-- The precision facts used by the local estimates, independently of how the
    enclosing powers of two are computed. N includes the scalar coordinate. -/
structure Precision (m n h M : Nat) (D τ : Rat) : Prop where
  scale : 1 ≤ D
  positive : 0 < τ
  tail : 4*D*(1/4)^M ≤ τ
  small : 2*(n : Rat)*τ ≤ 1/(12*D)
  depth : 2*(m : Rat)*D*(32*(↑(h+1) : Rat)*n*D^2*τ) ≤ 1/6
  final : 2*(m : Rat)*D^2*(32*(↑(h+1) : Rat)*n*D^2*τ) ≤ 1/32

variable {m n h M ell p : Nat}

private theorem scale_ge_one (h : Nat) : (1 : Rat) ≤ 2^(h+2) := by
  have t : 1 ≤ 2^(h+2) := Nat.two_pow_pos _
  simpa only [Rat.natCast_pow, Rat.natCast_ofNat, show ((1 : Nat) : Rat) = 1 by decide +kernel]
    using Rat.natCast_le_natCast.mpr t

private theorem precision_tail (h₁ : h+4 ≤ p) (h₂ : p ≤ M) :
    4*(2 : Rat)^(h+2)*(1/4)^M ≤ 1/2^p := by
  have hp : 4*2^(h+2)*2^p ≤ 4^M := by
    calc
      _ = 2^(2+(h+2)+p) := by rw [Nat.pow_add 2 (2+(h+2)), Nat.pow_add 2 2]
      _ ≤ 2^(2*M) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := by rw [Nat.pow_mul]
  have hq : 4*(2 : Rat)^(h+2)*2^p ≤ 4^M := by
    simpa only [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr hp
  have hf := Rat.mul_le_mul_of_nonneg_right hq (Rat.pow_nonneg (n := M) (by decide +kernel : (0 : Rat) ≤ 1/4))
  rw [← Lean.Grind.CommSemiring.mul_pow, show (4 : Rat) * (1/4) = 1 by decide +kernel,
    Lean.Grind.Semiring.one_pow] at hf
  have ht : (0 : Rat) < 2^p := Rat.pow_pos (by decide)
  apply Rat.le_of_mul_le_mul_right _ ht
  rw [Rat.div_mul_cancel (Rat.ne_of_gt ht)]
  grind

private theorem precision_small (hn : n ≤ 2^ell) (hs : ell+(h+2)+5 ≤ p) :
    2*(n : Rat)*(1/2^p) ≤ 1/(12*2^(h+2)) := by
  have hp : n*2^(h+2)*32 ≤ 2^p := by
    calc
      _ ≤ 2^ell*2^(h+2)*32 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)
      _ = 2^(ell+(h+2)+5) := by rw [Nat.pow_add 2 (ell+(h+2)), Nat.pow_add 2 ell]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hs
  have hq : (n : Rat)*2^(h+2)*32 ≤ 2^p := by
    simpa only [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr hp
  have hp' : (0 : Rat) < 2^p := Rat.pow_pos (by decide)
  have hD := scale_ge_one h
  have hu : (0 : Rat) < 12*2^(h+2) := by grind
  have hr := Rat.mul_le_mul_of_nonneg_left hq (Rat.le_of_lt (reciprocal_pos hp'))
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hp')] at hr
  apply Rat.le_of_mul_le_mul_right _ hu
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hu)]
  grind

private theorem precision_final (hm : m ≤ 2^ell) (hn : n ≤ 2^ell) (hh : h+1 ≤ 2^ell)
    (hs : ell+ell+ell+(h+2)*4+11 ≤ p) :
    2*(m : Rat)*(2^(h+2))^2*(32*(↑(h+1) : Rat)*n*(2^(h+2))^2*(1/2^p)) ≤ 1/32 := by
  have hp : m*(h+1)*n*(2^(h+2))^4*2048 ≤ 2^p := by
    calc
      _ ≤ 2^ell*2^ell*2^ell*(2^(h+2))^4*2048 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hm hh) hn))
      _ = 2^(ell+ell+ell+(h+2)*4+11) := by
        rw [Nat.pow_add 2 (ell+ell+ell+(h+2)*4), Nat.pow_add 2 (ell+ell+ell), Nat.pow_add 2 (ell+ell),
          Nat.pow_add 2 ell, Nat.pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hs
  have hq : (m : Rat)*(↑(h+1) : Rat)*n*(2^(h+2))^4*2048 ≤ 2^p := by
    simpa only [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr hp
  have ht : (0 : Rat) < 2^p := Rat.pow_pos (by decide)
  have hr := Rat.mul_le_mul_of_nonneg_left hq (Rat.le_of_lt (reciprocal_pos ht))
  rw [Rat.div_mul_cancel (Rat.ne_of_gt ht)] at hr
  grind

theorem precision (hell : m+n+h+8 ≤ 2^ell) (hp : 8*(h+ell+4) ≤ p) (hM : p ≤ M) :
    Precision m n h M (2^(h+2)) (1/2^p) := by
  have hD := scale_ge_one h
  have ht : (0 : Rat) < 1/2^p := reciprocal_pos (Rat.pow_pos (by decide))
  have hf := precision_final (m := m) (n := n) (h := h) (ell := ell) (p := p)
    (by omega) (by omega) (by omega) (by omega)
  refine ⟨hD, ht, precision_tail (by omega) hM, precision_small (ell := ell) (by omega) (by omega), ?_, hf⟩
  have hn : 0 ≤ 2*(m : Rat)*2^(h+2)*(32*(↑(h+1) : Rat)*n*(2^(h+2))^2*(1/2^p)) :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (by grind))
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide)
        Rat.natCast_nonneg) Rat.natCast_nonneg) (Rat.pow_nonneg (by grind))) (Rat.le_of_lt ht))
  have := Rat.mul_le_mul_of_nonneg_right hD hn
  grind

#print axioms precision

end CCV.Ball
