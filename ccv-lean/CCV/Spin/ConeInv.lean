import CCV.Spin.ConeDet
import CCV.Four.Mix

namespace CCV.Spin

open CCV.Four

variable {n : Nat}

private theorem rescale (s t : Rat) (A : Mat n) :
    scl s (scl t A) = scl (s * t) A := by
  apply Mat.ext
  · exact (Rat.mul_assoc ..).symm
  · intro i; exact (Rat.mul_assoc ..).symm

private theorem undo_sigma (hn : 2 ≤ n) (A : Mat n) :
    scl (sigma n) (scl (sigma n)⁻¹ A) = A := by
  rw [rescale, Rat.mul_inv_cancel _ (Rat.ne_of_gt (sigma_pos hn))]
  apply Mat.ext
  · exact Rat.one_mul _
  · intro i; exact Rat.one_mul _

theorem weighted_P_eq (hn : 2 ≤ n) (w : Z n) : weighted P w = scl (sigma n) (D w) :=
  (undo_sigma hn _).symm

theorem weighted_Q_eq (hn : 2 ≤ n) (w : Z n) : weighted Q w = scl (sigma n) (C w) :=
  (undo_sigma hn _).symm

private theorem det_rescale (t : Rat) (A : Mat n) : det (scl t A) = t * (t * det A) := by
  simp only [det, scl, dot_scale_left, dot_scale_right]
  grind

theorem det_weighted_P (hn : 2 ≤ n) (w : Z n) : det (weighted P w) = sigma n * delta w := by
  rw [weighted_P_eq hn, det_rescale, sigma_det_D hn]

theorem det_weighted_Q (hn : 2 ≤ n) (w : Z n) : det (weighted Q w) = sigma n * delta w := by
  rw [weighted_Q_eq hn, det_rescale, sigma_det_C hn]

-- All four identities are total coordinate identities. For full weights the
-- determinants on both sides are strictly positive, so these are actual inverses.
theorem inv_C (hn : 2 ≤ n) (w : Z n) : inv (C w) = weighted P (invWeights w) := by
  rw [inv, hat_C, D, rescale, ← Rat.inv_mul_rev, sigma_det_C hn, invWeights, weighted_scale]

theorem inv_D (hn : 2 ≤ n) (w : Z n) : inv (D w) = weighted Q (invWeights w) := by
  rw [inv, hat_D, C, rescale, ← Rat.inv_mul_rev, sigma_det_D hn, invWeights, weighted_scale]

theorem inv_weighted_P (hn : 2 ≤ n) (w : Z n) : inv (weighted P w) = C (invWeights w) := by
  rw [inv, det_weighted_P hn, ← weighted_Q, C, invWeights, weighted_scale,
    rescale, Rat.mul_comm (sigma n) (delta w), Rat.inv_mul_rev]

theorem inv_weighted_Q (hn : 2 ≤ n) (w : Z n) : inv (weighted Q w) = D (invWeights w) := by
  have h : hat (weighted Q w) = weighted P w := by
    rw [weighted_Q]
    refine Mat.ext rfl ?_; intro i; simp only [hat]; grind
  rw [inv, det_weighted_Q hn, h, D, invWeights, weighted_scale,
    rescale, Rat.mul_comm (sigma n) (delta w), Rat.inv_mul_rev]

theorem ellQ_inv_C (hn : 2 ≤ n) (w : Z n) (i : Fin n) :
    ellQ i (inv (C w)) = sigma n * r w i / delta w := by
  rw [ellQ_inv, ellP_C hn, det_C hn]
  simp only [Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv]; grind

theorem ellP_inv_D (hn : 2 ≤ n) (w : Z n) (i : Fin n) :
    ellP i (inv (D w)) = sigma n * r w i / delta w := by
  rw [ellP_inv, ellQ_D hn, det_D hn]
  simp only [Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv]; grind

private theorem reciprocal_sigma (hn : 2 ≤ n) (u v : Rat) :
    sigma n / (sigma n * u / v) = v / u := by
  simp only [Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv]
  have := Rat.mul_inv_cancel _ (Rat.ne_of_gt (sigma_pos hn))
  grind

theorem split_inv_C (hn : 2 ≤ n) (w : Z n) (i : Fin n) :
    sigma n / ellQ i (inv (C w)) = delta w / r w i := by
  rw [ellQ_inv_C hn, reciprocal_sigma hn]

theorem split_inv_D (hn : 2 ≤ n) (w : Z n) (i : Fin n) :
    sigma n / ellP i (inv (D w)) = delta w / r w i := by
  rw [ellP_inv_D hn, reciprocal_sigma hn]

#print axioms det_weighted_P
#print axioms det_weighted_Q
#print axioms inv_C
#print axioms inv_D
#print axioms inv_weighted_P
#print axioms inv_weighted_Q
#print axioms ellQ_inv_C
#print axioms ellP_inv_D
#print axioms split_inv_C
#print axioms split_inv_D

end CCV.Spin
