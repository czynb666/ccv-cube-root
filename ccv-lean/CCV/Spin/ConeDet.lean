import CCV.Spin.ConeSum
import CCV.Spin.PlaneReadout
import CCV.Four.Cone

namespace CCV.Spin

open CCV.Four

variable {n : Nat} {w : Z n}

private theorem scalar_mass (hn : 2 ≤ n) (w : Z n) :
    (C w).a + mass w / (n : Rat) = mass w := by
  rw [C_a, d_eq]
  simp only [Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv]
  have := Rat.mul_inv_cancel (n : Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega : 0 < n)))
  grind

private theorem mul_C_z (hn : 2 ≤ n) (w : Z n) (i : Fin n) :
    d n * (C w).z i = mass w / (n : Rat) - w i := by
  rw [C_z, Rat.mul_comm (d n), Rat.div_mul_cancel (Rat.ne_of_gt (d_pos hn))]

theorem ellP_C (hn : 2 ≤ n) (w : Z n) (i : Fin n) : ellP i (C w) = r w i := by
  rw [ellP_centered i (centered_C hn w), mul_C_z hn, r]
  have := scalar_mass hn w
  grind

theorem ellQ_D (hn : 2 ≤ n) (w : Z n) (i : Fin n) : ellQ i (D w) = r w i := by
  rw [← hat_C, ellQ_hat, ellP_C hn]

private theorem mul_diff (x y z : Rat) : x * (y - z) = x * y - x * z := by grind

-- Centering kills the constant coefficient of the first factor of the dot product.
private theorem mul_dot_C (hn : 2 ≤ n) (w : Z n) :
    d n * dot (C w).z (C w).z =
      sum (fun i => w i * w i) - mass w / (n : Rat) * mass w := by
  have e : (fun i => d n * ((C w).z i * (C w).z i)) =
      fun i => (mass w / (n : Rat)) * (C w).z i - w i * (C w).z i := by
    funext i; rw [← Rat.mul_assoc, mul_C_z hn]; grind
  have f : (fun i => d n * (w i * (C w).z i)) =
      fun i => (mass w / (n : Rat)) * w i - w i * w i := by
    funext i; rw [Rat.mul_comm (w i), ← Rat.mul_assoc, mul_C_z hn]; grind
  rw [dot, ← sum_mul, e, sum_sub, sum_mul, show sum (C w).z = 0 from centered_C hn w,
    Rat.mul_zero, mul_diff, ← sum_mul, f, sum_sub, sum_mul, mass]
  grind

theorem sigma_det_C (hn : 2 ≤ n) (w : Z n) : sigma n * det (C w) = delta w := by
  have ha : d n * (C w).a = mass w := by
    rw [C_a, Rat.mul_comm (d n), Rat.div_mul_cancel (Rat.ne_of_gt (d_pos hn))]
  have h : d n * det (C w) = mass w * mass w - sum (fun i => w i * w i) := by
    rw [det, mul_diff, ← Rat.mul_assoc, ha, mul_dot_C hn]
    have := scalar_mass hn w
    grind
  rw [d, ← delta_double] at h
  grind

theorem sigma_det_D (hn : 2 ≤ n) (w : Z n) : sigma n * det (D w) = delta w := by
  rw [← hat_C, ← sigma_det_C hn]
  simp only [det, hat, dot_neg_left, dot_neg_right]; grind

private theorem div_sigma (hn : 2 ≤ n) {t u : Rat} (h : sigma n * t = u) :
    t = u / sigma n := by
  rw [← h, Rat.mul_comm, Rat.div_def, Rat.mul_assoc,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (sigma_pos hn)), Rat.mul_one]

theorem det_C (hn : 2 ≤ n) (w : Z n) : det (C w) = delta w / sigma n :=
  div_sigma hn (sigma_det_C hn w)

theorem det_D (hn : 2 ≤ n) (w : Z n) : det (D w) = delta w / sigma n :=
  div_sigma hn (sigma_det_D hn w)

theorem det_C_pos (hn : 2 ≤ n) (hw : Full w) : 0 < det (C w) := by
  rw [det_C hn, Rat.div_def]; exact Rat.mul_pos hw.delta_pos (Rat.inv_pos.mpr (sigma_pos hn))

theorem det_D_pos (hn : 2 ≤ n) (hw : Full w) : 0 < det (D w) := by
  rw [det_D hn, Rat.div_def]; exact Rat.mul_pos hw.delta_pos (Rat.inv_pos.mpr (sigma_pos hn))

theorem C_a_pos (hn : 2 ≤ n) (hw : Full w) : 0 < (C w).a := by
  rw [C_a, Rat.div_def]; exact Rat.mul_pos hw.mass_pos (Rat.inv_pos.mpr (d_pos hn))

theorem D_a_pos (hn : 2 ≤ n) (hw : Full w) : 0 < (D w).a := by
  rw [D_a, ← C_a]; exact C_a_pos hn hw

#print axioms ellP_C
#print axioms ellQ_D
#print axioms sigma_det_C
#print axioms sigma_det_D
#print axioms det_C_pos
#print axioms det_D_pos

end CCV.Spin
