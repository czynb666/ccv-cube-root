import CCV.Spin.ConeInv
import CCV.Four.Charge

namespace CCV.Spin

open CCV.Four

variable {n : Nat} {w v : Z n} {i j : Fin n} {x y : Rat}

theorem inv_inv_C (hn : 2 ≤ n) (hw : Full w) : inv (inv (C w)) = C w := by
  rw [inv_C hn, inv_weighted_P hn, invWeights_invWeights hw]

theorem inv_inv_D (hn : 2 ≤ n) (hw : Full w) : inv (inv (D w)) = D w := by
  rw [inv_D hn, inv_weighted_Q hn, invWeights_invWeights hw]

theorem inv_C_twoK (hn : 2 ≤ n) (hw : Full w) (hv : Full v) :
    inv (C (twoK w v)) = add (inv (C w)) (inv (C v)) := by
  rw [inv_C hn, invWeights_twoK hw hv, weighted_plus, inv_C hn, inv_C hn]

theorem inv_D_twoK (hn : 2 ≤ n) (hw : Full w) (hv : Full v) :
    inv (D (twoK w v)) = add (inv (D w)) (inv (D v)) := by
  rw [inv_D hn, invWeights_twoK hw hv, weighted_plus, inv_D hn, inv_D hn]

theorem inv_C_atomK (hn : 2 ≤ n) (hw : Full w) (i : Fin n) (hx : 0 < x) :
    inv (C (atomK w i x)) = add (inv (C w)) (scl x⁻¹ (P i)) := by
  rw [inv_C hn, invWeights_atomK hw i hx, weighted_plus, weighted_spike, inv_C hn]

theorem inv_D_atomK (hn : 2 ≤ n) (hw : Full w) (i : Fin n) (hx : 0 < x) :
    inv (D (atomK w i x)) = add (inv (D w)) (scl x⁻¹ (Q i)) := by
  rw [inv_D hn, invWeights_atomK hw i hx, weighted_plus, weighted_spike, inv_D hn]

theorem C_twoK (hn : 2 ≤ n) (hw : Full w) (hv : Full v) :
    C (twoK w v) = inv (add (inv (C w)) (inv (C v))) := by
  rw [← inv_C_twoK hn hw hv, inv_inv_C hn (hw.twoK hv)]

theorem D_twoK (hn : 2 ≤ n) (hw : Full w) (hv : Full v) :
    D (twoK w v) = inv (add (inv (D w)) (inv (D v))) := by
  rw [← inv_D_twoK hn hw hv, inv_inv_D hn (hw.twoK hv)]

theorem C_atomK (hn : 2 ≤ n) (hw : Full w) (i : Fin n) (hx : 0 < x) :
    C (atomK w i x) = inv (add (inv (C w)) (scl x⁻¹ (P i))) := by
  rw [← inv_C_atomK hn hw i hx, inv_inv_C hn (hw.atomK i hx)]

theorem D_atomK (hn : 2 ≤ n) (hw : Full w) (i : Fin n) (hx : 0 < x) :
    D (atomK w i x) = inv (add (inv (D w)) (scl x⁻¹ (Q i))) := by
  rw [← inv_D_atomK hn hw i hx, inv_inv_D hn (hw.atomK i hx)]

theorem C_twoK_formula (w v : Z n) : C (twoK w v) =
    scl (delta (plus w v))⁻¹ (add (scl (delta v) (C w)) (scl (delta w) (C v))) := by
  rw [twoK, C_scale, C_plus, C_scale, C_scale]

theorem D_twoK_formula (w v : Z n) : D (twoK w v) =
    scl (delta (plus w v))⁻¹ (add (scl (delta v) (D w)) (scl (delta w) (D v))) := by
  rw [twoK, D_scale, D_plus, D_scale, D_scale]

theorem C_atomK_formula (w : Z n) (i : Fin n) (x : Rat) : C (atomK w i x) =
    scl (x + r w i)⁻¹ (add (scl x (C w)) (scl (delta w / sigma n) (Q i))) := by
  rw [atomK, C_scale, C_plus, C_scale, C_spike]

theorem D_atomK_formula (w : Z n) (i : Fin n) (x : Rat) : D (atomK w i x) =
    scl (x + r w i)⁻¹ (add (scl x (D w)) (scl (delta w / sigma n) (P i))) := by
  rw [atomK, D_scale, D_plus, D_scale, D_spike]

theorem C_packed (i j : Fin n) (x y : Rat) : C (plus (spike i x) (spike j y)) =
    scl (sigma n)⁻¹ (add (scl x (Q i)) (scl y (Q j))) := by
  rw [C, weighted_plus, weighted_spike, weighted_spike]

theorem D_packed (i j : Fin n) (x y : Rat) : D (plus (spike i x) (spike j y)) =
    scl (sigma n)⁻¹ (add (scl x (P i)) (scl y (P j))) := by
  rw [D, weighted_plus, weighted_spike, weighted_spike]

theorem det_pack_P (hn : 2 ≤ n) (hij : i ≠ j) (x y : Rat) :
    det (add (scl x (P i)) (scl y (P j))) = sigma n * (x * y) := by
  rw [← weighted_spike P, ← weighted_spike P, ← weighted_plus, det_weighted_P hn,
    delta_packed hij]

theorem det_pack_Q (hn : 2 ≤ n) (hij : i ≠ j) (x y : Rat) :
    det (add (scl x (Q i)) (scl y (Q j))) = sigma n * (x * y) := by
  rw [← weighted_spike Q, ← weighted_spike Q, ← weighted_plus, det_weighted_Q hn,
    delta_packed hij]

-- Inversion exchanges the two labels' coefficients before taking reciprocals.
private theorem packed_recip (hij : i ≠ j) (hx : 0 < x) (hy : 0 < y) :
    invWeights (plus (spike i x) (spike j y)) = plus (spike i y⁻¹) (spike j x⁻¹) := by
  rw [invWeights, delta_packed hij, Rat.inv_mul_rev]
  have := Rat.mul_inv_cancel _ (Rat.ne_of_gt hx)
  have := Rat.mul_inv_cancel _ (Rat.ne_of_gt hy)
  funext k
  simp only [scale, plus, spike]
  grind

theorem inv_C_packed (hn : 2 ≤ n) (hij : i ≠ j) (hx : 0 < x) (hy : 0 < y) :
    inv (C (plus (spike i y) (spike j x))) = add (scl x⁻¹ (P i)) (scl y⁻¹ (P j)) := by
  rw [inv_C hn, packed_recip hij hy hx, weighted_plus, weighted_spike, weighted_spike]

theorem inv_D_packed (hn : 2 ≤ n) (hij : i ≠ j) (hx : 0 < x) (hy : 0 < y) :
    inv (D (plus (spike i y) (spike j x))) = add (scl x⁻¹ (Q i)) (scl y⁻¹ (Q j)) := by
  rw [inv_D hn, packed_recip hij hy hx, weighted_plus, weighted_spike, weighted_spike]

theorem inv_pack_P (hn : 2 ≤ n) (hij : i ≠ j) (hx : 0 < x) (hy : 0 < y) :
    inv (add (scl x⁻¹ (P i)) (scl y⁻¹ (P j))) = C (plus (spike i y) (spike j x)) := by
  rw [← weighted_spike P, ← weighted_spike P, ← weighted_plus, inv_weighted_P hn,
    packed_recip hij (Rat.inv_pos.mpr hx) (Rat.inv_pos.mpr hy), Rat.inv_inv, Rat.inv_inv]

theorem inv_pack_Q (hn : 2 ≤ n) (hij : i ≠ j) (hx : 0 < x) (hy : 0 < y) :
    inv (add (scl x⁻¹ (Q i)) (scl y⁻¹ (Q j))) = D (plus (spike i y) (spike j x)) := by
  rw [← weighted_spike Q, ← weighted_spike Q, ← weighted_plus, inv_weighted_Q hn,
    packed_recip hij (Rat.inv_pos.mpr hx) (Rat.inv_pos.mpr hy), Rat.inv_inv, Rat.inv_inv]

#print axioms C_twoK
#print axioms D_twoK
#print axioms C_atomK
#print axioms D_atomK
#print axioms C_twoK_formula
#print axioms D_twoK_formula
#print axioms C_atomK_formula
#print axioms D_atomK_formula
#print axioms det_pack_P
#print axioms det_pack_Q
#print axioms inv_pack_P
#print axioms inv_pack_Q

end CCV.Spin
