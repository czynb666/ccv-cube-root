import CCV.Ball.Base

namespace CCV.Ball

variable {V : Type} [Space V] {X T E Y Z : V → V} {D e l t : Rat}

/-- Moving E across the pairing suffices, even without vector extensionality. -/
theorem SA.polar (h : SA E) (u v : V) :
    q E (addV u v) - q E (subV u v) = 4 * ip v (E u) := by
  unfold q
  rw [ip_add_left, ip_sub_left, h u (addV u v), h v (addV u v),
    h u (subV u v), h v (subV u v), ip_add_right, ip_add_right,
    ip_sub_right, ip_sub_right, ip_symm (E u) v, ← h v u]
  grind

private theorem norm_sum (u v : V) :
    N (addV u v) + N (subV u v) = 2 * (N u + N v) := by
  simp only [N, ip_add_left, ip_sub_left, ip_add_right, ip_sub_right]
  grind

theorem Err.polarize (h : Err e E) (hs : SA E) (u v : V) :
    -e * (N u + N v) ≤ 2 * ip v (E u) ∧ 2 * ip v (E u) ≤ e * (N u + N v) := by
  have hp := hs.polar u v
  have hn := congrArg (fun z => e * z) (norm_sum u v)
  have hp₁ := h.1 (addV u v)
  have hp₂ := h.2 (addV u v)
  have hm₁ := h.1 (subV u v)
  have hm₂ := h.2 (subV u v)
  grind

private theorem mul_recip {x : Rat} (hx : 0 < x) : x * (1/x) = 1 := by
  rw [Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel _ (Rat.ne_of_gt hx)]

/-- The upper side of the ball gains at least as much as the lower side. -/
theorem reciprocal_drop (hl : l ≤ 1) (ht : 0 ≤ t) (hk : 0 < l - t) :
    1/l + t ≤ 1/(l - t) := by
  have h0 : 0 < l := by grind
  have he := mul_recip h0
  have h1 : 1 ≤ 1/l := by
    apply Rat.le_of_mul_le_mul_left _ h0
    rw [Rat.mul_one, he]
    exact hl
  have hm := Rat.mul_le_mul_of_nonneg_right (show l - t ≤ 1/l by grind) ht
  apply Rat.le_of_mul_le_mul_left _ hk
  rw [mul_recip hk]
  grind

private theorem cover (hX : Lower (1/D) X) (hD : 0 < D) (he : 0 ≤ e) (u : V) :
    0 ≤ q X u ∧ e * N u ≤ D * e * q X u := by
  have hx := hX u
  have hi : 0 ≤ 1/D := by
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.le_of_lt (Rat.inv_pos.mpr hD)
  have hm := Rat.mul_le_mul_of_nonneg_left hx (Rat.le_of_lt hD)
  rw [← Rat.mul_assoc, mul_recip hD, Rat.one_mul] at hm
  refine ⟨Rat.le_trans (Rat.mul_nonneg hi (N_nonneg u)) hx, ?_⟩
  rw [Rat.mul_comm D, Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_left hm he

/-- The perturbation is self-adjoint; the unperturbed T need not be. -/
theorem B_residual (hX : Lower (1/D) X) (hE : Err e E) (hs : SA E)
    (hD : 0 < D) (he : 0 ≤ e) (hl : l ≤ 1) (hk : 0 < l - D*e) (T : V → V) (u v : V) :
    B l X T u v ≤ B (l - D*e) X (fun w => addV (T w) (E w)) u v := by
  obtain ⟨hp, hp'⟩ := cover hX hD he (addV u v)
  have hm := (cover hX hD he (subV u v)).2
  have hr := reciprocal_drop hl (Rat.mul_nonneg (Rat.le_of_lt hD) he) hk
  have ha := Rat.mul_le_mul_of_nonneg_right hr hp
  have hn := congrArg (fun z => e * z) (norm_sum u v)
  have hc := (hE.polarize hs u v).2
  unfold B
  rw [ip_add_right]
  grind

theorem InBall.residual (h : InBall l X T) (hX : Lower (1/D) X) (hE : Err e E)
    (hs : SA E) (hD : 0 < D) (he : 0 ≤ e) (hl : l ≤ 1) (hk : 0 < l - D*e) :
    InBall (l - D*e) X (fun w => addV (T w) (E w)) :=
  fun u v => Rat.le_trans (h u v) (B_residual hX hE hs hD he hl hk T u v)

theorem err_sub_iff_near : Err e (fun w => subV (Z w) (Y w)) ↔ Near e Z Y := by
  simp only [Err, Lower, Upper, Near, q, ip_sub_right]
  exact ⟨fun h u => ⟨h.1 u, h.2 u⟩, fun h => ⟨fun u => (h u).1, fun u => (h u).2⟩⟩

/-- For residuals defined by subtraction, reconstruction only holds in the pairing. -/
theorem InBall.perturb (h : InBall l X T) (hX : Lower (1/D) X) (hZ : Near e Z T)
    (hs : SA (fun w => subV (Z w) (T w))) (hD : 0 < D) (he : 0 ≤ e)
    (hl : l ≤ 1) (hk : 0 < l - D*e) : InBall (l - D*e) X Z := by
  intro u v
  have hz := h.residual hX (err_sub_iff_near.mpr hZ) hs hD he hl hk u v
  unfold B at hz
  rw [ip_add_right, ip_sub_right, show ip v (T u) + (ip v (Z u) - ip v (T u)) =
    ip v (Z u) by grind] at hz
  exact hz

/-- At the center the two diagonal bounds suffice; no symmetry is needed. -/
theorem Sandwich.perturb (h : Sandwich l X Y) (hX : Lower (1/D) X) (hZ : Near e Z Y)
    (hD : 0 < D) (he : 0 ≤ e) (hl : l ≤ 1) (hk : 0 < l - D*e) :
    Sandwich (l - D*e) X Z := by
  intro u
  obtain ⟨hp, hm⟩ := cover hX hD he u
  have hr := reciprocal_drop hl (Rat.mul_nonneg (Rat.le_of_lt hD) he) hk
  have ha := Rat.mul_le_mul_of_nonneg_right hr hp
  have hy := h u
  have hz := hZ u
  grind

theorem Sandwich.residual (h : Sandwich l X Y) (hX : Lower (1/D) X) (hE : Err e E)
    (hD : 0 < D) (he : 0 ≤ e) (hl : l ≤ 1) (hk : 0 < l - D*e) :
    Sandwich (l - D*e) X (fun w => addV (Y w) (E w)) := by
  apply h.perturb hX _ hD he hl hk
  intro u
  have h₁ := hE.1 u
  have h₂ := hE.2 u
  unfold q at h₁ h₂ ⊢
  rw [ip_add_right]
  grind

private theorem reciprocal_loss (hl : 1/2 ≤ l) (hu : l ≤ 1) :
    0 ≤ 1/l - 1 ∧ 1/l - 1 ≤ 2 * (1 - l) := by
  have hp : 0 < l := by grind
  have hc := mul_recip hp
  have hgap := Rat.mul_nonneg (show 0 ≤ 2*l - 1 by grind) (show 0 ≤ 1 - l by grind)
  constructor <;> apply Rat.le_of_mul_le_mul_left _ hp <;> grind

/-- Convert a center sandwich to an absolute bound without any lower bound on X. -/
theorem Sandwich.near_of_loss (h : Sandwich l X Y) (hX : Upper D X) (hD : 0 ≤ D)
    (hl : 1/2 ≤ l) (hu : l ≤ 1) (ht : 1 - l ≤ t) : Near (2*t*D) Y X := by
  intro u
  have hy := h u
  obtain ⟨hi, hi'⟩ := reciprocal_loss hl hu
  have hn := Rat.mul_nonneg hD (N_nonneg u)
  have hlo := Rat.mul_le_mul_of_nonneg_left (hX u) (show 0 ≤ 1 - l by grind)
  have hhi := Rat.mul_le_mul_of_nonneg_left (hX u) hi
  have hlo' := Rat.mul_le_mul_of_nonneg_right (show 1 - l ≤ 2*t by grind) hn
  have hhi' := Rat.mul_le_mul_of_nonneg_right (show 1/l - 1 ≤ 2*t by grind) hn
  grind

theorem Sandwich.center_error {m : Rat} (h : Sandwich l X Y) (hX : Upper D X)
    (hD : 0 ≤ D) (hl : 1/2 ≤ l) (hu : l ≤ 1) (hbudget : 1 - l ≤ m*D*e) :
    Near (2*m*D^2*e) Y X := by
  rw [show 2*m*D^2*e = 2*(m*D*e)*D by grind]
  exact h.near_of_loss hX hD hl hu hbudget

#print axioms SA.polar
#print axioms Err.polarize
#print axioms reciprocal_drop
#print axioms B_residual
#print axioms InBall.residual
#print axioms err_sub_iff_near
#print axioms InBall.perturb
#print axioms Sandwich.perturb
#print axioms Sandwich.residual
#print axioms Sandwich.near_of_loss
#print axioms Sandwich.center_error

end CCV.Ball
