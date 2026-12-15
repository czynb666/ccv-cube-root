import CCV.Four.Base
import CCV.Four.SuperQuad

namespace CCV.Four

variable {n : Nat} {w v : Fin n → Rat} {i : Fin n}

private theorem sum_other_sq_div (w : Fin n → Rat) (i : Fin n) :
    sum (fun j => if j = i then 0 else w j * w j / r w i) =
      (sum (fun j => w j * w j) - w i * w i) / r w i := by
  rw [Rat.div_def, Rat.mul_comm _ (r w i)⁻¹, ← sum_spike i (w i * w i),
    ← sum_sub, ← sum_mul]
  apply congrArg sum
  funext j
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl, spike, ite_eq_left rfl]
    grind
  · rw [ite_eq_right h, spike, ite_eq_right h, Rat.div_def]
    grind

/-- Twice the normalized determinant is linear minus the contributions
from precisely the coordinates other than `i`. -/
theorem twice_delta_div_r (h : 0 < r w i) :
    2 * (delta w / r w i) = mass w + w i -
      sum (fun j => if j = i then 0 else w j * w j / r w i) := by
  rw [sum_other_sq_div]
  exact twice_quad_div (mass w) (w i) (sum (fun j => w j * w j)) h

private theorem sum_other_sq_div_le (hw : 0 < r w i) (hv : 0 < r v i) :
    sum (fun j => if j = i then 0 else plus w v j * plus w v j / r (plus w v) i) ≤
      sum (fun j => if j = i then 0 else w j * w j / r w i) +
      sum (fun j => if j = i then 0 else v j * v j / r v i) := by
  rw [← sum_add]
  apply sum_mono
  intro j
  by_cases h : j = i
  · simp only [ite_eq_left h, Rat.add_zero]
    exact Rat.le_refl
  · simp only [ite_eq_right h, r_plus]
    exact sq_div_add_le (w j) (v j) hw hv

/-- The fixed-coordinate inequality needs only positivity of the two
denominators, even when the weights outside that coordinate are signed. -/
theorem div_superadd_of_pos (hw : 0 < r w i) (hv : 0 < r v i) :
    delta w / r w i + delta v / r v i ≤ delta (plus w v) / r (plus w v) i := by
  have h : 0 < r (plus w v) i := by rw [r_plus]; grind
  apply Rat.le_of_mul_le_mul_left _ (by decide : (0 : Rat) < 2)
  rw [Rat.mul_add, twice_delta_div_r hw, twice_delta_div_r hv, twice_delta_div_r h,
    mass_plus, plus]
  have := sum_other_sq_div_le hw hv
  grind

#print axioms twice_delta_div_r
#print axioms div_superadd_of_pos

end CCV.Four
