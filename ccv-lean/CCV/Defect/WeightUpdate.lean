import CCV.Defect.Basic

namespace CCV.Defect

variable {p a b : Rat}

theorem mix_pos (hp : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 < a) (hb : 0 < b) :
    0 < mix p a b := by
  rcases Rat.le_iff_eq_or_lt.mp hp with h | h
  · have hpa := Rat.mul_pos h ha
    have hpb := Rat.mul_nonneg ((Rat.le_iff_sub_nonneg _ _).mp hp1) (Rat.le_of_lt hb)
    unfold mix
    grind
  · rw [← h, mix]
    grind

theorem theta_compl (hd : mix p a b ≠ 0) :
    1 - theta p a b = (1 - p) * b / mix p a b := by
  have h : theta p a b + (1 - p) * b / mix p a b = 1 := by
    rw [theta, Rat.div_def, Rat.div_def, ← Rat.add_mul]
    exact Rat.mul_inv_cancel (mix p a b) hd
  grind

theorem theta_range (hp : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 < a) (hb : 0 < b) :
    0 ≤ theta p a b ∧ theta p a b ≤ 1 := by
  have hd := mix_pos hp hp1 ha hb
  have hi := Rat.le_of_lt (Rat.inv_pos.mpr hd)
  constructor
  · exact Rat.mul_nonneg (Rat.mul_nonneg hp (Rat.le_of_lt ha)) hi
  · rw [Rat.le_iff_sub_nonneg, theta_compl (Rat.ne_of_gt hd)]
    exact Rat.mul_nonneg
      (Rat.mul_nonneg ((Rat.le_iff_sub_nonneg _ _).mp hp1) (Rat.le_of_lt hb)) hi

private theorem update_term (r x x' d : Rat) (hx : 0 < x) :
    r * x / d * (x' / x) = r * x' / d := by
  calc
    _ = r * (x' / x * x) / d := by
      simp only [Rat.div_def]
      grind
    _ = _ := by rw [Rat.div_mul_cancel (Rat.ne_of_gt hx)]

/-- The new gate divided by the old gate uses the exact, unrounded weight. -/
theorem mix_update (hp : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 < a) (hb : 0 < b)
    (a' b' : Rat) : mix p a' b' / mix p a b = mix (theta p a b) (a' / a) (b' / b) := by
  change _ = theta p a b * (a' / a) + (1 - theta p a b) * (b' / b)
  rw [theta_compl (Rat.ne_of_gt (mix_pos hp hp1 ha hb)), theta,
    update_term _ _ _ _ ha, update_term _ _ _ _ hb]
  rw [Rat.div_def, Rat.div_def, Rat.div_def, ← Rat.add_mul]
  rfl

theorem local_update (y y' g g' : Rat) :
    (y' / g') / (y / g) = (y' / y) / (g' / g) := by
  simp only [Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv]
  grind

theorem inv_update (a a' : Rat) : (1 / a') / (1 / a) = 1 / (a' / a) := by
  simp only [Rat.div_def, Rat.one_mul]
  rw [Rat.inv_mul_rev, Rat.inv_inv, Rat.mul_comm]

theorem recip_update (y y' a a' : Rat) :
    (y' / (1 / a')) / (y / (1 / a)) = (y' / y) * (a' / a) := by
  rw [local_update, inv_update, Rat.div_def (y' / y), Rat.div_def 1, Rat.one_mul, Rat.inv_inv]

#print axioms mix_pos
#print axioms theta_compl
#print axioms theta_range
#print axioms mix_update
#print axioms local_update
#print axioms inv_update
#print axioms recip_update

end CCV.Defect
