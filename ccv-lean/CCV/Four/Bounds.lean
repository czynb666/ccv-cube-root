import CCV.Four.Cone
import CCV.Four.Mix
import CCV.Four.Super

namespace CCV.Four

variable {n : Nat} {w v : Fin n → Rat} {x : Rat}

theorem Full.atomK_pair (hw : Full w) (i : Fin n) (hx : 0 < x) :
    (x + r w i) * a (Four.atomK w i x) ≤ x * a w + a w * b w := by
  obtain ⟨j, hj⟩ := (hw.atomK i hx).exists_max
  rw [← hj, mul_r_atomK hw i hx, hw.ab]
  have := Rat.mul_le_mul_of_nonneg_left (r_le_a w j) (Rat.le_of_lt hx)
  have := hw.delta_pos
  split <;> grind

/-- The scalar inequality `δ ≤ rᵢ a` takes the place of a matrix-order argument. -/
theorem Full.atomK_max (hw : Full w) (i : Fin n) (hx : 0 < x) : a (Four.atomK w i x) ≤ a w := by
  apply Rat.le_of_mul_le_mul_left _ (atomDen_pos hw i hx)
  apply Rat.le_trans (hw.atomK_pair i hx)
  rw [hw.ab, Rat.add_mul]
  exact Rat.add_le_add_left.mpr (hw.delta_le_r_mul_a i)

theorem Full.atomK_product_le (hw : Full w) (i : Fin n) (hx : 0 < x) :
    a (Four.atomK w i x) * b (Four.atomK w i x) ≤ a w * b w := by
  rw [(hw.atomK i hx).ab, hw.ab]
  apply Rat.le_of_mul_le_mul_left _ (atomDen_pos hw i hx)
  rw [mul_delta_atomK hw i hx, Rat.add_mul]
  have := Rat.mul_pos (hw.r_pos i) hw.delta_pos
  grind

theorem Full.atomK_total (hw : Full w) (i : Fin n) (hx : 0 < x) :
    (x + r w i) * a (Four.atomK w i x) * b (Four.atomK w i x) = x * a w * b w := by
  rw [Rat.mul_assoc, (hw.atomK i hx).ab, mul_delta_atomK hw i hx, Rat.mul_assoc, hw.ab]

theorem Full.plus_max (hw : Full w) (hv : Full v) : a (Four.plus w v) ≤ a w + a v := by
  have := hw.a_pos
  have := hv.a_pos
  apply a_le (by grind)
  intro i
  rw [r_plus]
  exact Rat.le_trans (Rat.add_le_add_right.mpr (r_le_a w i))
    (Rat.add_le_add_left.mpr (r_le_a v i))

theorem Full.plus_product_le (hw : Full w) (hv : Full v) :
    a (Four.plus w v) * b (Four.plus w v) ≤ a w * b w + a v * b v + (a w + b w) * (a v + b v) := by
  rw [(hw.plus hv).ab, hw.ab, hv.ab]
  apply Rat.le_trans (delta_plus_upper hw hv)
  apply Rat.add_le_add_left.mpr
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hw.mass_le (Rat.le_of_lt hv.mass_pos))
    (Rat.mul_le_mul_of_nonneg_left hv.mass_le (Rat.le_trans (Rat.le_of_lt hw.mass_pos) hw.mass_le))

theorem Full.twoK_max (hw : Full w) (hv : Full v) : a (Four.twoK w v) ≤ a (Four.plus w v) := by
  apply a_le (Rat.le_of_lt (hw.plus hv).a_pos)
  intro i
  apply Rat.le_trans _ (r_le_a (Four.plus w v) i)
  apply Rat.le_of_mul_le_mul_left _ (hw.plus hv).delta_pos
  rw [mul_r_twoK hw hv, r_plus, Rat.mul_add (delta (Four.plus w v))]
  have k := delta_plus_lower hw hv
  have := hw.delta_pos
  have := hv.delta_pos
  exact Rat.le_trans (Rat.add_le_add_right.mpr
    (Rat.mul_le_mul_of_nonneg_right (by grind : delta v ≤ delta (Four.plus w v))
      (Rat.le_of_lt (hw.r_pos i)))) (Rat.add_le_add_left.mpr
    (Rat.mul_le_mul_of_nonneg_right (by grind : delta w ≤ delta (Four.plus w v))
      (Rat.le_of_lt (hv.r_pos i))))

theorem Full.twoK_triple (hw : Full w) (hv : Full v) :
    a (Four.plus w v) * b (Four.plus w v) * a (Four.twoK w v) ≤ a w * a v * (b w + b v) := by
  obtain ⟨i, hi⟩ := (hw.twoK hv).exists_max
  rw [(hw.plus hv).ab, ← hi, mul_r_twoK hw hv]
  calc
    _ ≤ delta v * a w + delta w * a v :=
      Rat.le_trans (Rat.add_le_add_right.mpr
        (Rat.mul_le_mul_of_nonneg_left (r_le_a w i) (Rat.le_of_lt hv.delta_pos)))
        (Rat.add_le_add_left.mpr
          (Rat.mul_le_mul_of_nonneg_left (r_le_a v i) (Rat.le_of_lt hw.delta_pos)))
    _ = _ := by rw [← hw.ab, ← hv.ab]; grind

theorem Full.twoK_pair (hw : Full w) (hv : Full v) :
    a (Four.plus w v) * a (Four.twoK w v) ≤ a w * a v := by
  apply Rat.le_of_mul_le_mul_right _ (hw.plus hv).b_pos
  rw [Rat.mul_assoc, Rat.mul_comm (a (Four.twoK w v)), ← Rat.mul_assoc]
  exact Rat.le_trans (hw.twoK_triple hv) (Rat.mul_le_mul_of_nonneg_left (hw.b_superadd hv)
    (Rat.le_of_lt (Rat.mul_pos hw.a_pos hv.a_pos)))

theorem Full.twoK_total (hw : Full w) (hv : Full v) :
    a (Four.plus w v) * b (Four.plus w v) * a (Four.twoK w v) * b (Four.twoK w v) =
      a w * b w * a v * b v := by
  rw [(hw.plus hv).ab, Rat.mul_assoc, (hw.twoK hv).ab, mul_delta_twoK hw hv,
    hw.ab, Rat.mul_assoc, hv.ab]

#print axioms Full.atomK_max
#print axioms Full.atomK_total
#print axioms Full.twoK_max
#print axioms Full.twoK_pair
#print axioms Full.twoK_triple
#print axioms Full.twoK_total

end CCV.Four
