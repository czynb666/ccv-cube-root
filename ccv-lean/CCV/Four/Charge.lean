import CCV.Four.ChargeWeights
import CCV.Four.Cone

namespace CCV.Four

variable {n : Nat} {w : Fin n → Rat} {t : Rat}

theorem uniform_full_iff (hn : 2 ≤ n) (ht : 0 ≤ t) : Full (uniform n t) ↔ 0 < t := by
  refine ⟨fun hu => ?_, fun hp => (uniform_slots hn hp).1⟩
  have h := hu.a_pos
  rwa [a_uniform hn ht] at h

theorem full_charge (hn : 2 ≤ n) (hw : Full w) (ht : 0 ≤ t) : Full (charge w t) := by
  constructor
  · intro i
    have := hw.nonneg i
    have := uniform_nonneg hn ht i
    rw [charge, plus]
    grind
  · rw [delta_charge w hn]
    have := hw.delta_pos
    have := Rat.mul_nonneg ht (Rat.le_of_lt hw.mass_pos)
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt (sigma_pos hn)) ht) ht
    grind

theorem a_charge (hn : 2 ≤ n) (hw : Full w) (ht : 0 ≤ t) : a (charge w t) = a w + t := by
  have upper : a (charge w t) ≤ a w + t := by
    have := hw.a_pos
    apply a_le (by grind)
    intro i
    rw [r_charge w hn]
    exact Rat.add_le_add_right.mpr (r_le_a w i)
  obtain ⟨i, hi⟩ := hw.exists_max
  have lower := r_le_a (charge w t) i
  rw [r_charge w hn, hi] at lower
  grind

theorem b_charge (hn : 2 ≤ n) (hw : Full w) (ht : 0 ≤ t) :
    b w ≤ b (charge w t) ∧ b (charge w t) ≤ b w + t := by
  have lo : b w ≤ mass w := by
    apply Rat.le_trans hw.b_le_a
    apply a_le (Rat.le_of_lt hw.mass_pos)
    intro i
    have := hw.nonneg i
    rw [r]
    grind
  simp only [b, delta_charge w hn, a_charge hn hw ht]
  exact charge_bounds hw.a_pos hw.ab lo hw.mass_le (Rat.le_of_lt (sigma_pos hn))
    (sigma_le_one hn) ht

theorem delta_charge_le (hn : 2 ≤ n) (hw : Full w) (ht : 0 ≤ t) :
    delta (charge w t) ≤ (a w + t) * (b w + t) := by
  rw [← (full_charge hn hw ht).ab, a_charge hn hw ht]
  have := hw.a_pos
  exact Rat.mul_le_mul_of_nonneg_left (b_charge hn hw ht).2 (by grind)

theorem b_charge_diff (hn : 2 ≤ n) (hw : Full w) (ht : 0 ≤ t) :
    b (charge w t) - b w = t * (mass w - b w + sigma n * t) / (a w + t) := by
  have h := (full_charge hn hw ht).ab
  rw [a_charge hn hw ht, delta_charge w hn, ← hw.ab] at h
  have e : t * (mass w - b w + sigma n * t) = (b (charge w t) - b w) * (a w + t) := by
    grind
  have hp : 0 < a w + t := by have := hw.a_pos; grind
  rw [e, Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hp), Rat.mul_one]

/-- Ordered slot growth for a full certificate in either direction. -/
theorem charge_slots (hn : 2 ≤ n) (hw : Full w) (ht : 0 ≤ t) :
    Full (charge w t) ∧ a (charge w t) = a w + t ∧
    b w ≤ b (charge w t) ∧ b (charge w t) ≤ b w + t :=
  ⟨full_charge hn hw ht, a_charge hn hw ht, b_charge hn hw ht⟩

theorem correction_size (hn : 2 ≤ n) (ht : t = 1 ∨ t = 1 / sigma n) :
    0 < t ∧ t ≤ 2 := by
  rcases ht with rfl | rfl
  · decide
  · refine ⟨?_, inv_sigma_le_two hn⟩
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.inv_pos.mpr (sigma_pos hn)

theorem initial_slots (hn : 2 ≤ n) (ht : t = 1 ∨ t = 1 / sigma n) :
    Full (uniform n t) ∧ a (uniform n t) ≤ 2 ∧ b (uniform n t) ≤ 2 := by
  obtain ⟨hp, h2⟩ := correction_size hn ht
  obtain ⟨hu, ha, _, hb⟩ := uniform_slots hn hp
  exact ⟨hu, ha.symm ▸ h2, Rat.le_trans hb h2⟩

theorem correction_slots (hn : 2 ≤ n) (hw : Full w) (ht : t = 1 ∨ t = 1 / sigma n) :
    Full (charge w t) ∧ a (charge w t) ≤ a w + 2 ∧ b (charge w t) ≤ b w + 2 := by
  obtain ⟨hp, h2⟩ := correction_size hn ht
  obtain ⟨hu, ha, _, hb⟩ := charge_slots hn hw (Rat.le_of_lt hp)
  rw [ha]
  exact ⟨hu, Rat.add_le_add_left.mpr h2, Rat.le_trans hb (Rat.add_le_add_left.mpr h2)⟩

variable {i j : Fin n} {x y : Rat}

theorem delta_packed (hij : i ≠ j) (x y : Rat) :
    delta (plus (spike i x) (spike j y)) = x * y := by
  have sq : (fun k => plus (spike i x) (spike j y) k * plus (spike i x) (spike j y) k) =
      (fun k => spike i (x * x) k + spike j (y * y) k) := by
    funext k
    simp only [plus, spike]
    grind
  rw [delta, mass_plus, mass_spike, mass_spike, sq, sum_add, sum_spike, sum_spike]
  grind

private theorem third_index (hn : 3 ≤ n) (i j : Fin n) : ∃ k, k ≠ i ∧ k ≠ j := by
  suffices ∃ k : Nat, k < n ∧ i.val ≠ k ∧ j.val ≠ k by
    obtain ⟨k, hk, hi, hj⟩ := this
    exact ⟨⟨k, hk⟩, fun e => hi (congrArg Fin.val e.symm), fun e => hj (congrArg Fin.val e.symm)⟩
  by_cases h0 : i.val ≠ 0 ∧ j.val ≠ 0
  · exact ⟨0, by omega, h0⟩
  by_cases h1 : i.val ≠ 1 ∧ j.val ≠ 1
  · exact ⟨1, by omega, h1⟩
  exact ⟨2, by omega, by omega⟩

/-- A third atom sees the entire mass, so the maximum is attained away
from the two weights, regardless of which one is larger. -/
theorem packed_slots (hn : 3 ≤ n) (hij : i ≠ j) (hx : 0 < x) (hy : 0 < y) :
    Full (plus (spike i x) (spike j y)) ∧
    a (plus (spike i x) (spike j y)) = x + y ∧
    b (plus (spike i x) (spike j y)) = x * y / (x + y) := by
  have pos (k : Fin n) : 0 ≤ plus (spike i x) (spike j y) k := by
    simp only [plus, spike]
    grind
  have upper : a (plus (spike i x) (spike j y)) ≤ x + y := by
    apply a_le (by grind)
    intro k
    rw [r, mass_plus, mass_spike, mass_spike]
    have := pos k
    grind
  obtain ⟨k, hki, hkj⟩ := third_index hn i j
  have lower := r_le_a (plus (spike i x) (spike j y)) k
  rw [r, mass_plus, mass_spike, mass_spike, plus, spike, spike, ite_eq_right hki,
    ite_eq_right hkj, Rat.zero_add] at lower
  have ha : a (plus (spike i x) (spike j y)) = x + y := by grind
  refine ⟨⟨pos, ?_⟩, ha, ?_⟩
  · rw [delta_packed hij]; exact Rat.mul_pos hx hy
  · rw [b, ha, delta_packed hij]

theorem packed_slots_swap (hn : 3 ≤ n) (hij : i ≠ j) (hx : 0 < x) (hy : 0 < y) :
    Full (plus (spike i y) (spike j x)) ∧
    a (plus (spike i y) (spike j x)) = x + y ∧
    b (plus (spike i y) (spike j x)) = x * y / (x + y) := by
  rw [Rat.add_comm x y, Rat.mul_comm x y]
  exact packed_slots hn hij hy hx

#print axioms uniform_full_iff
#print axioms delta_charge_le
#print axioms b_charge_diff
#print axioms charge_slots
#print axioms initial_slots
#print axioms correction_slots
#print axioms delta_packed
#print axioms packed_slots
#print axioms packed_slots_swap

end CCV.Four
