import CCV.Ball.Freeze
import CCV.Ball.Precision
import CCV.Ball.Probes
import CCV.Ball.Rounding

namespace CCV.Ball

variable {V W : Type} [Space V] [Space W] {L m n : Nat} {D e τ : Rat}
    {X T : V → V} {A s Y F G R : W → W} {C : Nat → W → W}

/-- M=L+1 retained coefficients. The center uses its own, tighter parameter. -/
structure Estimate (L m : Nat) (D e : Rat) (A s : W → W) (C : Nat → W → W) : Prop where
  parameter : 5/12 ≤ rate .series D e m
  radius : b (rate .series D e m) ≤ 119/120
  endpoint : Sandwich (rate .series D e m) A s
  lower : Lower (1/(3*D)) s
  upper : Upper (3*D) s
  center : Sandwich (rate .center D e m) A (C 0)
  center_error : Near (2*(m : Rat)*D^2*e) (C 0) A
  coeff (k : Nat) : 0 < k → k ≤ L → Err (D*2^k) (C k)
  tail : Near (4*D*(1/4)^(L+1)) s (eval8 (L+1) C)

/-- Assemble the two inductions from row equations, and perform the slot tests. -/
theorem estimate (hD : 0 < D) (he : 0 ≤ e) (hb : 2*(m : Rat)*D*e ≤ 1/6)
    (hl : Lower (1/D) A) (hu : Upper D A) (sx : SA X)
    (hseries : Chain .series D e m X T) (hcenter : Chain .center D e m A (C 0))
    (slots : SlotTests L X T A C s) : Estimate L m D e A s C := by
  have hp := (rate_bounds .series hD he hb).1
  have hball : InBall (rate .series D e m) X T := hseries.sound hD he hb
  obtain ⟨hs, _, hc, ht⟩ := slots.readout hball sx hp (hl.psd (Rat.le_of_lt (reciprocal_pos hD))) hu
  exact ⟨hp, b_le_119 hp, hs, hs.endpoint_lower hD hp hl, hs.endpoint_upper hD hp hu,
    hcenter.sound hD he hb, hcenter.center_error hD he hb hu, hc, ht⟩

theorem Precision.estimate_at {h : Nat} (hp : Precision m n h (L+1) D τ)
    (he : 0 ≤ e) (hcap : e ≤ 32*(↑(h+1) : Rat)*n*D^2*τ)
    (hl : Lower (1/D) A) (hu : Upper D A) (sx : SA X)
    (hseries : Chain .series D e m X T) (hcenter : Chain .center D e m A (C 0))
    (slots : SlotTests L X T A C s) : Estimate L m D e A s C ∧ Near (1/32) (C 0) A := by
  have hD := hp.scale
  have hD' : 0 ≤ D := by grind
  have hm : 0 ≤ 2*(m : Rat) := Rat.mul_nonneg (by decide) Rat.natCast_nonneg
  have hb := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hcap (Rat.mul_nonneg hm hD')) hp.depth
  have hs := estimate (by grind) he hb hl hu sx hseries hcenter slots
  have hf := Rat.mul_le_mul_of_nonneg_left hcap (Rat.mul_nonneg hm (Rat.pow_nonneg (n := 2) hD'))
  exact ⟨hs, hs.center_error.mono (Rat.le_trans hf hp.final)⟩

/-- The first n vector coordinates are independent; the total count N is n+1. -/
theorem Estimate.rounded (h : Estimate L m D e A s C) (hD : 1 ≤ D) (ht : 0 ≤ τ)
    (htail : 4*D*(1/4)^(L+1) ≤ τ) (hsmall : 2*(↑(n+1) : Rat)*τ ≤ 1/(12*D))
    (hr : Rounding n τ Y (eval8 (L+1) C)) :
    Near (2*(↑(n+1) : Rat)*τ) Y s ∧ Lower (1/(4*D)) Y ∧ Err (4*D) Y := by
  have hy := hr.with_tail ht htail h.tail
  have hlo := hy.rounded_lower (by grind : 0 < D) hsmall h.lower
  have hp := hlo.psd (Rat.le_of_lt (reciprocal_pos (by grind)))
  refine ⟨hy, hlo, ?_, hy.rounded_upper hD hsmall h.upper⟩
  intro u
  have h₁ := Rat.mul_nonneg (show 0 ≤ 4*D by grind) (N_nonneg u)
  have h₂ := hp u
  grind

/-- One row at one stage: only the frozen endpoint equation and pairing tests
    connect these numerical bounds to the concrete coefficient computation. -/
theorem Estimate.local_step (h : Estimate L m D e A s C) (hD : 1 ≤ D) (ht : 0 ≤ τ)
    (htail : 4*D*(1/4)^(L+1) ≤ τ) (hsmall : 2*(↑(n+1) : Rat)*τ ≤ 1/(12*D))
    (hr : Rounding n τ Y (eval8 (L+1) C)) (hold : Err e R)
    (hfrozen : ∀ u, q s u = q F u + q R u)
    (hrow : RowChange D (2*(↑(n+1) : Rat)*τ) G F) :
    Lower (1/(4*D)) Y ∧ Err (4*D) Y ∧
    Near (32*(↑(n+1) : Rat)*D^2*τ) (diff Y G) R ∧
    Near (e+32*(↑(n+1) : Rat)*D^2*τ) Y G := by
  obtain ⟨hy, hlo, hwidth⟩ := h.rounded hD ht htail hsmall hr
  exact ⟨hlo, hwidth, hrow.frozen_step hD ht hsmall hy hold hfrozen⟩

#print axioms estimate
#print axioms Precision.estimate_at
#print axioms Estimate.rounded
#print axioms Estimate.local_step

end CCV.Ball
