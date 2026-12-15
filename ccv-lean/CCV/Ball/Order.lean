import CCV.Ball.Base

namespace CCV.Ball

variable {V : Type} [Space V] {X Y Xi Yi : V → V} {l c d e : Rat}

theorem reciprocal_pos (hc : 0 < c) : 0 < 1 / c := by
  rw [Rat.div_def, Rat.one_mul]
  exact Rat.inv_pos.mpr hc

theorem Lower.psd (h : Lower c X) (hc : 0 ≤ c) : PSD X :=
  fun u => Rat.le_trans (Rat.mul_nonneg hc (N_nonneg u)) (h u)

theorem lower_unit (hc : 0 < c) (h : Lower (1/c) X) (u : V) : N u ≤ c * q X u := by
  have hh := Rat.mul_le_mul_of_nonneg_left (h u) (Rat.le_of_lt hc)
  rwa [← Rat.mul_assoc, Rat.mul_comm c, Rat.div_mul_cancel (Rat.ne_of_gt hc), Rat.one_mul] at hh

private theorem q_sub_scaled (h : SA X) (u v : V) (r : Rat) :
    q X (subV u (smulV r v)) = q X u - 2*r*ip u (X v) + r*r*q X v := by
  unfold q
  rw [ip_sub_left, ip_smul_left, h u, h v, ip_sub_right, ip_sub_right, ip_smul_right,
    ip_smul_right, ip_symm (X u) u, ip_symm (X v) v, ← h u v, ip_symm (X v) u]
  grind

/-- Variational inverse identity, with no square root or matrix diagonalization. -/
theorem inverse_variational (h : SA X) (hi : ∀ u, X (Xi u) = u) (u v : V) :
    q Xi u = 2 * ip u v - q X v + q X (subV v (Xi u)) := by
  unfold q
  rw [ip_sub_left, h v (subV v (Xi u)), h (Xi u), hi, ip_sub_right, ip_sub_right, ip_symm (X v) v,
    ← h v (Xi u), hi, ip_symm v u]
  grind

/-- Directly compare B[v - c B⁻¹u] with zero at v = A⁻¹u.
    For this direction only B needs to be self-adjoint and nonnegative. -/
theorem inverse_order_scaled (hc : 0 < c) (hy : SA Y) (py : PSD Y)
    (ix : ∀ u, X (Xi u) = u) (iy : ∀ u, Y (Yi u) = u)
    (h : ∀ v, q Y v ≤ c * q X v) (u : V) : q Xi u ≤ c * q Yi u := by
  have hh := py (subV (Xi u) (smulV c (Yi u)))
  rw [q_sub_scaled hy, iy, ip_symm (Xi u) u, show q Y (Yi u) = q Yi u by
    rw [q, iy, ip_symm, q]] at hh
  have hv := h (Xi u)
  rw [show q X (Xi u) = q Xi u by rw [q, ix, ip_symm, q]] at hv
  change 0 ≤ q Y (Xi u) - 2*c*q Xi u + c*c*q Yi u at hh
  apply Rat.le_of_mul_le_mul_left _ hc
  grind

theorem inverse_order (hy : SA Y) (py : PSD Y)
    (ix : ∀ u, X (Xi u) = u) (iy : ∀ u, Y (Yi u) = u)
    (h : ∀ v, q Y v ≤ q X v) (u : V) : q Xi u ≤ q Yi u := by
  simpa only [Rat.one_mul] using inverse_order_scaled (c := 1) (by decide) hy py ix iy
    (fun v => by rw [Rat.one_mul]; exact h v) u

theorem inverse_upper (hc : 0 < c) (hx : Lower (1/c) X) (ix : ∀ u, X (Xi u) = u) :
    Upper c Xi :=
  inverse_order_scaled (Y := id) (Yi := id) hc (fun _ _ => rfl) N_nonneg ix
    (fun _ => rfl) (lower_unit hc hx)

theorem sandwich_inverse (hl : 0 < l) (hx : SA X) (px : PSD X) (hy : SA Y)
    (ix : ∀ u, X (Xi u) = u) (iy : ∀ u, Y (Yi u) = u)
    (hs : Sandwich l X Y) : Sandwich l Xi Yi := by
  have py : PSD Y := fun u => Rat.le_trans (Rat.mul_nonneg (Rat.le_of_lt hl) (px u)) (hs u).1
  have hr := reciprocal_pos hl
  have hrev (u : V) : q X u ≤ 1/l * q Y u := by
    have h := Rat.mul_le_mul_of_nonneg_left (hs u).1 (Rat.le_of_lt hr)
    rwa [← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt hl), Rat.one_mul] at h
  intro u
  refine ⟨?_, inverse_order_scaled hr hx px iy ix hrev u⟩
  have h := inverse_order_scaled hr hy py ix iy (fun v => (hs v).2) u
  have hh := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt hl)
  rwa [← Rat.mul_assoc, Rat.mul_comm l (1/l), Rat.div_mul_cancel (Rat.ne_of_gt hl),
    Rat.one_mul] at hh

private theorem inverse_diff_one (hc : 0 < c) (hd : 0 < d) (he : 0 ≤ e)
    (hx : Lower (1/c) X) (hy : Lower (1/d) Y) (sy : SA Y)
    (ix : ∀ u, X (Xi u) = u) (iy : ∀ u, Y (Yi u) = u)
    (hdiff : ∀ u, q Y u - q X u ≤ e * N u) (u : V) :
    q Xi u - q Yi u ≤ c*d*e*N u := by
  have hc' := Rat.mul_nonneg (Rat.le_of_lt hc) he
  have hcomp (v : V) : q Y v ≤ (1+c*e) * q X v := by
    have hh := Rat.mul_le_mul_of_nonneg_left (lower_unit hc hx v) he
    have hv := hdiff v
    grind
  have h := inverse_order_scaled (by grind : 0 < 1+c*e) sy
    (hy.psd (Rat.le_of_lt (reciprocal_pos hd))) ix iy hcomp u
  have h' := Rat.mul_le_mul_of_nonneg_left (inverse_upper hd hy iy u) hc'
  grind

/-- Symmetric perturbation bound for inverse quadratic tests. -/
theorem near_inverse (hc : 0 < c) (hd : 0 < d) (he : 0 ≤ e)
    (hx : Lower (1/c) X) (hy : Lower (1/d) Y) (sx : SA X) (sy : SA Y)
    (ix : ∀ u, X (Xi u) = u) (iy : ∀ u, Y (Yi u) = u)
    (hdiff : Near e X Y) : Near (c*d*e) Xi Yi := by
  intro u
  have h := inverse_diff_one hd hc he hy hx sx iy ix (fun v => (hdiff v).2) u
  refine ⟨by grind, inverse_diff_one hc hd he hx hy sy ix iy ?_ u⟩
  intro v
  have hh := (hdiff v).1
  grind

#print axioms inverse_variational
#print axioms inverse_order_scaled
#print axioms inverse_order
#print axioms inverse_upper
#print axioms sandwich_inverse
#print axioms near_inverse

end CCV.Ball
