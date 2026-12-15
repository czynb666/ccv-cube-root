import CCV.Four.Base
import CCV.Four.ChargeScalar

namespace CCV.Four

variable {n : Nat} {t : Rat}

def uniform (n : Nat) (t : Rat) : Fin n → Rat := fun _ => t / ((n : Rat) - 1)

def charge (w : Fin n → Rat) (t : Rat) := plus w (uniform n t)

theorem charge_zero (n : Nat) (t : Rat) :
    charge (fun _ : Fin n => 0) t = uniform n t := by
  funext i
  rw [charge, plus, Rat.zero_add]

theorem uniform_nonneg (hn : 2 ≤ n) (ht : 0 ≤ t) (i : Fin n) : 0 ≤ uniform n t i := by
  rw [uniform, Rat.div_def]
  exact Rat.mul_nonneg ht (Rat.le_of_lt (Rat.inv_pos.mpr (charge_denom_pos hn)))

theorem mass_uniform (n : Nat) (t : Rat) : mass (uniform n t) = 2 * sigma n * t :=
  (sum_const n _).trans (uniform_mass_sigma n t)

theorem r_uniform (hn : 2 ≤ n) (t : Rat) (i : Fin n) : r (uniform n t) i = t := by
  rw [r, mass_uniform, ← uniform_mass_sigma, uniform_mass_eq hn, uniform]
  grind

theorem r_charge (w : Fin n → Rat) (hn : 2 ≤ n) (t : Rat) (i : Fin n) :
    r (charge w t) i = r w i + t := by
  rw [charge, r_plus, r_uniform hn]

private theorem sum_shift_sq (w : Fin n → Rat) (u : Rat) :
    sum (fun i => (w i + u) * (w i + u)) =
      sum (fun i => w i * w i) + 2 * u * mass w + (n : Rat) * (u * u) := by
  rw [mass, ← sum_mul, ← sum_add, ← sum_const, ← sum_add]
  apply congrArg sum
  funext i
  grind

/-- The uniform increment contributes `t` times the old mass and its own
determinant. This polynomial identity does not require full support. -/
theorem delta_charge (w : Fin n → Rat) (hn : 2 ≤ n) (t : Rat) :
    delta (charge w t) = delta w + t * mass w + sigma n * t * t := by
  have h : mass (uniform n t) = (n : Rat) * (t / ((n : Rat) - 1)) := sum_const n _
  rw [charge, delta, mass_plus, h, delta]
  simp only [plus, uniform, sum_shift_sq]
  exact charge_quad _ _ _ _ _ _ (uniform_mass_eq hn t) (uniform_mass_sigma n t)

theorem delta_uniform (hn : 2 ≤ n) (t : Rat) :
    delta (uniform n t) = sigma n * t * t := by
  have hz : mass (fun _ : Fin n => 0) = 0 := by rw [mass, sum_const, Rat.mul_zero]
  have hd : delta (fun _ : Fin n => 0) = 0 := by rw [delta, hz, sum_const]; grind
  have h := delta_charge (fun _ : Fin n => 0) hn t
  rw [charge_zero, hd, hz, Rat.mul_zero, Rat.zero_add, Rat.zero_add] at h
  exact h

theorem a_uniform (hn : 2 ≤ n) (ht : 0 ≤ t) : a (uniform n t) = t := by
  have h : a (uniform n t) ≤ t := a_le ht fun i => by rw [r_uniform hn]; exact Rat.le_refl
  have k := r_le_a (uniform n t) ⟨0, by omega⟩
  rw [r_uniform hn] at k
  grind

theorem b_uniform (hn : 2 ≤ n) (ht : 0 ≤ t) : b (uniform n t) = sigma n * t := by
  rw [b, delta_uniform hn, a_uniform hn ht, Rat.div_def]
  by_cases h : t = 0
  · rw [h, Rat.mul_zero, Rat.mul_zero, Rat.zero_mul]
  · rw [Rat.mul_assoc (sigma n * t), Rat.mul_inv_cancel _ h, Rat.mul_one]

/-- Both slot formulas hold even for the degenerate zero increment. -/
theorem charge_zero_slots (hn : 2 ≤ n) (ht : 0 ≤ t) :
    a (charge (fun _ : Fin n => 0) t) = t ∧
    b (charge (fun _ : Fin n => 0) t) = sigma n * t := by
  rw [charge_zero]
  exact ⟨a_uniform hn ht, b_uniform hn ht⟩

theorem uniform_slots (hn : 2 ≤ n) (ht : 0 < t) :
    Full (uniform n t) ∧ a (uniform n t) = t ∧
    b (uniform n t) = sigma n * t ∧ b (uniform n t) ≤ t := by
  have ht' := Rat.le_of_lt ht
  refine ⟨⟨uniform_nonneg hn ht', ?_⟩, a_uniform hn ht', b_uniform hn ht', ?_⟩
  · rw [delta_uniform hn]
    exact Rat.mul_pos (Rat.mul_pos (sigma_pos hn) ht) ht
  · rw [b_uniform hn ht']
    simpa only [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right (sigma_le_one hn) ht'

#print axioms r_charge
#print axioms delta_charge
#print axioms charge_zero_slots
#print axioms uniform_slots

end CCV.Four
