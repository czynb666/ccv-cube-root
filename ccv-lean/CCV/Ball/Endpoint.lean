import CCV.Ball.Order

namespace CCV.Ball

variable {V : Type} [Space V] {X S Y Si Yi : V → V} {D l δ : Rat}

theorem Sandwich.endpoint_lower (h : Sandwich l X S) (hD : 0 < D)
    (hl : 5/12 ≤ l) (hx : Lower (1/D) X) : Lower (1/(3*D)) S := by
  have hp : 0 < 3*D := by grind
  intro u
  apply Rat.le_of_mul_le_mul_left _ hp
  rw [← Rat.mul_assoc, Rat.mul_comm (3*D), Rat.div_mul_cancel (Rat.ne_of_gt hp), Rat.one_mul]
  have hq := lower_unit hD hx u
  have hl' := Rat.mul_le_mul_of_nonneg_left (h u).1 (Rat.le_of_lt hp)
  have hm := Rat.mul_le_mul_of_nonneg_left (show 1 ≤ 3*l by grind)
    (Rat.le_trans (N_nonneg u) hq)
  grind

theorem Sandwich.endpoint_upper (h : Sandwich l X S) (hD : 0 < D)
    (hl : 5/12 ≤ l) (hx : Upper D X) : Upper (3*D) S := by
  have hp : 0 < l := by grind
  have hrec : 1/l ≤ 3 := by
    apply Rat.le_of_mul_le_mul_right _ hp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)]
    grind
  intro u
  have h₁ := Rat.mul_le_mul_of_nonneg_left (hx u) (Rat.le_of_lt (reciprocal_pos hp))
  have h₂ := Rat.mul_le_mul_of_nonneg_right hrec (Rat.mul_nonneg (Rat.le_of_lt hD) (N_nonneg u))
  have h₃ := (h u).2
  grind

private theorem reserve (hD : 0 < D) (hδ : δ ≤ 1/(12*D)) :
    1/(4*D) + δ ≤ 1/(3*D) := by
  have h₁ := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt (by grind : 0 < 4*D))
  have h₂ := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt (by grind : 0 < 3*D))
  have h₃ := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt (by grind : 0 < 12*D))
  have h₄ := Rat.mul_le_mul_of_nonneg_right hδ (Rat.le_of_lt hD)
  apply Rat.le_of_mul_le_mul_right _ hD
  grind

theorem Near.rounded_lower (h : Near δ Y S) (hD : 0 < D) (hδ : δ ≤ 1/(12*D))
    (hs : Lower (1/(3*D)) S) : Lower (1/(4*D)) Y := by
  intro u
  have h₁ := Rat.mul_le_mul_of_nonneg_right (reserve hD hδ) (N_nonneg u)
  have h₂ := hs u
  have h₃ := (h u).1
  grind

theorem Near.rounded_upper (h : Near δ Y S) (hD : 1 ≤ D) (hδ : δ ≤ 1/(12*D))
    (hs : Upper (3*D) S) : Upper (4*D) Y := by
  have h₀ : 1/(12*D) ≤ 1 := by
    have hp : 0 < 12*D := by grind
    apply Rat.le_of_mul_le_mul_right _ hp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)]
    grind
  intro u
  have h₁ := Rat.mul_le_mul_of_nonneg_right (show δ ≤ D by grind) (N_nonneg u)
  have h₂ := hs u
  have h₃ := (h u).2
  grind

/-- The two different lower bounds give 4D times 3D, not (4D)^2. -/
theorem Near.inverse_12 (h : Near δ Y S) (hD : 0 < D) (hp : 0 ≤ δ) (hδ : δ ≤ 1/(12*D))
    (hs : Lower (1/(3*D)) S) (sy : SA Y) (ss : SA S)
    (iy : ∀ u, Y (Yi u) = u) (is : ∀ u, S (Si u) = u) : Near (12*D^2*δ) Yi Si := by
  rw [show 12*D^2*δ = (4*D)*(3*D)*δ by grind]
  exact near_inverse (by grind : 0 < 4*D) (by grind : 0 < 3*D) hp
    (h.rounded_lower hD hδ hs) hs sy ss iy is h

/-- Scalar and one independent vector coordinate, using tests f, P_i f and Q_i f. -/
theorem coordinate_width {r d z : Rat} (hD : 0 ≤ D) (h : Err D Y) (hd : 1 ≤ d)
    (f p t : V) (hf : N f = 1) (hp : 2 * N p = 1) (ht : 2 * N t = 1)
    (hr : r = q Y f) (hz : 2*d*z = 2*q Y p - 2*q Y t) :
    (-D ≤ r ∧ r ≤ D) ∧ (-D ≤ z ∧ z ≤ D) := by
  have test (v : V) (hv : 2 * N v = 1) : -D ≤ 2*q Y v ∧ 2*q Y v ≤ D := by
    have hv' : N v = 1/2 := by grind
    have hlo := h.1 v
    have hhi := h.2 v
    rw [hv'] at hlo hhi
    grind
  have h₁ := h.1 f
  have h₂ := h.2 f
  rw [hf] at h₁ h₂
  have h₃ := test p hp
  have h₄ := test t ht
  have h₅ := Rat.mul_le_mul_of_nonneg_right hd hD
  have hd' : 0 < d := by grind
  refine ⟨by grind, Rat.le_of_mul_le_mul_left ?_ hd', Rat.le_of_mul_le_mul_left ?_ hd'⟩ <;> grind

#print axioms Sandwich.endpoint_lower
#print axioms Sandwich.endpoint_upper
#print axioms Near.rounded_lower
#print axioms Near.rounded_upper
#print axioms Near.inverse_12
#print axioms coordinate_width

end CCV.Ball
