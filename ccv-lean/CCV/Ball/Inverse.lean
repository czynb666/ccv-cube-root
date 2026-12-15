import CCV.Ball.Base

namespace CCV.Ball

variable {V : Type} [Space V] {X Y T U : V → V} {l : Rat}

private theorem inv_b_pos (hl : 0 < l) (hl' : l < 1) : 0 < b l := by
  have : 1 < 1 / l := by rw [Rat.lt_div_iff hl, Rat.one_mul]; exact hl'
  unfold b
  grind

private theorem inv_ab (hl : 0 < l) : a l * a l = b l * b l + 1 := by
  have : 1 / l * l = 1 := Rat.div_mul_cancel (Rat.ne_of_gt hl)
  unfold a b
  grind

-- The pairing laws suffice; no vector extensionality or linearity of T is needed.
private theorem pair_swap (hX : SA X) (x y : V) : ip x (X y) = ip y (X x) :=
  (hX x y).trans (ip_symm _ _)

private theorem pair_add (hX : SA X) (z x y : V) :
    ip z (X (addV x y)) = ip z (X x) + ip z (X y) := by
  rw [hX z, ip_add_right, hX z x, hX z y]

private theorem pair_sub (hX : SA X) (z x y : V) :
    ip z (X (subV x y)) = ip z (X x) - ip z (X y) := by
  rw [hX z, ip_sub_right, hX z x, hX z y]

private theorem pair_smul (hX : SA X) (c : Rat) (z x : V) :
    ip z (X (smulV c x)) = c * ip z (X x) := by
  rw [hX z, ip_smul_right, hX z x]

private theorem B_expand (hX : SA X) (l : Rat) (T : V → V) (u v : V) :
    B l X T u v = b l * (q X u + q X v) + 2 * a l * ip v (X u) - 2 * ip v (T u) := by
  simp only [B, q, a, b, ip_add_left, ip_sub_left, pair_add hX, pair_sub hX, pair_swap hX u v]
  grind

/-- The two-vector expression left after eliminating the second test vector. -/
def inverseGap (l : Rat) (X Y : V → V) (u t : V) : Rat :=
  2 * a l * ip u t - q X u - q Y t

def inverseResidual (l : Rat) (Y : V → V) (u t v : V) : V :=
  addV (subV (smulV (b l) v) (Y t)) (smulV (a l) u)

def inverseTest (l : Rat) (Y : V → V) (u t : V) : V :=
  smulV (b l)⁻¹ (subV (Y t) (smulV (a l) u))

private theorem residual_expand (hX : SA X) (hXY : ∀ t, X (Y t) = t) (l : Rat) (u t v : V) :
    q X (inverseResidual l Y u t v) =
      b l * b l * q X v + q Y t + a l * a l * q X u +
        2 * a l * b l * ip v (X u) - 2 * b l * ip v t - 2 * a l * ip u t := by
  simp only [inverseResidual, q, ip_add_left, ip_sub_left, ip_smul_left,
    pair_add hX, pair_sub hX, pair_smul hX, hXY, pair_swap hX (Y t), pair_swap hX u v,
    ip_symm (Y t) t]
  grind

theorem inverse_complete (hl : 0 < l) (hX : SA X) (hXY : ∀ t, X (Y t) = t)
    (T : V → V) (u v : V) :
    b l * B l X T u v = q X (inverseResidual l Y u (T u) v) + inverseGap l X Y u (T u) := by
  rw [B_expand hX, residual_expand hX hXY, inv_ab hl, inverseGap]
  grind

-- Vanishing in the pairing is enough, even if the form is degenerate.
private theorem residual_null (hb : 0 < b l) (Y : V → V) (u t z : V) :
    ip (inverseResidual l Y u t (inverseTest l Y u t)) z = 0 := by
  simp only [inverseResidual, inverseTest, ip_add_left, ip_sub_left, ip_smul_left]
  rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hb)]
  grind

theorem inverse_at_test (hl : 0 < l) (hl' : l < 1) (hX : SA X) (hXY : ∀ t, X (Y t) = t)
    (T : V → V) (u : V) :
    b l * B l X T u (inverseTest l Y u (T u)) = inverseGap l X Y u (T u) := by
  rw [inverse_complete hl hX hXY, q, residual_null (inv_b_pos hl hl'), Rat.zero_add]

theorem inverse_elim_at (hl : 0 < l) (hl' : l < 1) (hX : SA X) (pX : PSD X)
    (hXY : ∀ t, X (Y t) = t) (T : V → V) (u : V) :
    (∀ v, 0 ≤ B l X T u v) ↔ 0 ≤ inverseGap l X Y u (T u) := by
  have hb := inv_b_pos hl hl'
  constructor
  · intro h
    rw [← inverse_at_test hl hl' hX hXY]
    exact Rat.mul_nonneg (Rat.le_of_lt hb) (h _)
  · intro h v
    apply Rat.le_of_mul_le_mul_left _ hb
    rw [Rat.mul_zero, inverse_complete hl hX hXY]
    exact Rat.le_trans (pX _) (by simpa only [Rat.add_zero] using
      (Rat.add_le_add_left (c := q X (inverseResidual l Y u (T u) v))).mpr h)

theorem inverse_elim_iff (hl : 0 < l) (hl' : l < 1) (hX : SA X) (pX : PSD X)
    (hXY : ∀ t, X (Y t) = t) (T : V → V) :
    InBall l X T ↔ ∀ u, 0 ≤ inverseGap l X Y u (T u) :=
  forall_congr' (inverse_elim_at hl hl' hX pX hXY T)

theorem inverseGap_swap (l : Rat) (X Y : V → V) (u t : V) :
    inverseGap l X Y u t = inverseGap l Y X t u := by
  rw [inverseGap, inverseGap, ip_symm u t]
  grind

theorem SA.of_right_inverse (hX : SA X) (hXY : ∀ t, X (Y t) = t) : SA Y := by
  intro u v
  simpa only [hXY] using (hX (Y u) (Y v)).symm

theorem PSD.of_right_inverse (pX : PSD X) (hXY : ∀ t, X (Y t) = t) : PSD Y := by
  intro u
  simpa only [q, hXY, ip_symm (Y u) u] using pX (Y u)

/-- A right inverse of T suffices to move the ball bound forward. -/
theorem InBall.of_right_inverse (h : InBall l X T) (hl : 0 < l) (hl' : l < 1)
    (hX : SA X) (pX : PSD X) (hXY : InvPair X Y) (hTU : ∀ t, T (U t) = t) : InBall l Y U := by
  apply (inverse_elim_iff hl hl' (hX.of_right_inverse hXY.1) (pX.of_right_inverse hXY.1) hXY.2 U).mpr
  intro t
  have step := (inverse_elim_iff hl hl' hX pX hXY.1 T).mp h (U t)
  rwa [hTU, inverseGap_swap] at step

theorem InBall.inv (h : InBall l X T) (hl : 0 < l) (hl' : l < 1)
    (hX : SA X) (pX : PSD X) (hXY : InvPair X Y) (hTU : InvPair T U) : InBall l Y U :=
  h.of_right_inverse hl hl' hX pX hXY hTU.1

theorem inverse_iff (hl : 0 < l) (hl' : l < 1) (hX : SA X) (pX : PSD X)
    (hXY : InvPair X Y) (hTU : InvPair T U) : InBall l X T ↔ InBall l Y U := by
  refine ⟨fun h => h.inv hl hl' hX pX hXY hTU, fun h => ?_⟩
  exact h.of_right_inverse hl hl' (hX.of_right_inverse hXY.1) (pX.of_right_inverse hXY.1)
    ⟨hXY.2, hXY.1⟩ hTU.2

#print axioms inverse_complete
#print axioms inverse_at_test
#print axioms inverse_elim_at
#print axioms inverse_elim_iff
#print axioms inverseGap_swap
#print axioms SA.of_right_inverse
#print axioms PSD.of_right_inverse
#print axioms InBall.of_right_inverse
#print axioms InBall.inv
#print axioms inverse_iff

end CCV.Ball
