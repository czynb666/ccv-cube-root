import CCV.Four.Base

namespace CCV.Four

variable {n : Nat} {w : Fin n → Rat}

def omitAt (w : Fin n → Rat) (i j : Fin n) : Rat := if j = i then 0 else w j

theorem mass_omitAt (w : Fin n → Rat) (i : Fin n) : mass (omitAt w i) = r w i := by
  have e : omitAt w i = fun j => w j - spike i (w i) j := by
    funext j
    by_cases h : j = i
    · subst j; simp [omitAt, spike, Rat.sub_self]
    · simp [omitAt, spike, h]; grind
  rw [e, mass, sum_sub, sum_spike]; rfl

theorem omitAt_nonneg (h : ∀ i, 0 ≤ w i) (i j : Fin n) : 0 ≤ omitAt w i j := by
  rw [omitAt]; split; exact Rat.le_refl; exact h j

theorem le_r (h : ∀ i, 0 ≤ w i) {i j : Fin n} (hne : j ≠ i) : w j ≤ r w i := by
  simpa only [mass_omitAt, omitAt, ite_eq_right hne] using le_mass (omitAt_nonneg h i) j

theorem delta_double (w : Fin n → Rat) :
    delta w * 2 = mass w * mass w - sum (fun i => w i * w i) := by
  rw [delta, Rat.div_mul_cancel (by decide : (2 : Rat) ≠ 0)]

theorem delta_nonneg (h : ∀ i, 0 ≤ w i) : 0 ≤ delta w := by
  have k := sum_mono (fun i => Rat.mul_le_mul_of_nonneg_right (le_mass h i) (h i))
  rw [sum_mul] at k
  change sum (fun i => w i * w i) ≤ mass w * mass w at k
  have := delta_double w
  grind

theorem delta_omitAt (w : Fin n → Rat) (i : Fin n) :
    delta w = w i * r w i + delta (omitAt w i) := by
  have e : (fun j => omitAt w i j * omitAt w i j) = omitAt (fun j => w j * w j) i := by
    funext j; simp only [omitAt]; split <;> simp
  have h := delta_double (omitAt w i)
  have hsq := mass_omitAt (fun j => w j * w j) i
  unfold r mass at hsq
  rw [mass_omitAt, e, hsq, r] at h
  have := delta_double w
  rw [r]; grind

theorem weight_mul_r_le (h : ∀ i, 0 ≤ w i) (i : Fin n) : w i * r w i ≤ delta w := by
  have := delta_nonneg (omitAt_nonneg h i)
  rw [delta_omitAt w i]; grind

theorem r_nonneg (h : ∀ i, 0 ≤ w i) (i : Fin n) : 0 ≤ r w i := by
  rw [← mass_omitAt]; exact sum_nonneg (omitAt_nonneg h i)

theorem Full.r_pos (hw : Full w) (i : Fin n) : 0 < r w i := by
  have hsq := le_mass (w := fun j => w j * w j)
    (fun j => Rat.mul_nonneg (hw.nonneg j) (hw.nonneg j)) i
  rw [mass] at hsq
  have hp := hw.delta_pos
  have hd := delta_double w
  have hr := r_nonneg hw.nonneg i
  rw [r] at hr ⊢
  grind

theorem exists_pos_of_mass_pos (h : 0 < mass w) : ∃ i, 0 < w i := by
  apply Classical.byContradiction
  intro hn
  have k := sum_mono (w := w) (v := fun _ => 0)
    (fun i => Classical.byContradiction (fun he => hn ⟨i, Rat.not_le.mp he⟩))
  rw [sum_const, Rat.mul_zero] at k
  exact Rat.not_le.mpr h k

theorem Full.mass_pos (hw : Full w) : 0 < mass w := by
  have h : 0 ≤ mass w := sum_nonneg hw.nonneg
  have hsq := sum_nonneg (fun i => Rat.mul_nonneg (hw.nonneg i) (hw.nonneg i))
  have hd := delta_double w
  have hp := hw.delta_pos
  apply Rat.not_le.mp
  intro k
  rw [show mass w = 0 by grind, Rat.zero_mul] at hd
  grind

theorem Full.other (hw : Full w) (i : Fin n) : ∃ j, j ≠ i ∧ 0 < w j := by
  have hp := hw.r_pos i
  rw [← mass_omitAt] at hp
  obtain ⟨j, hj⟩ := exists_pos_of_mass_pos hp
  rw [omitAt] at hj
  split at hj
  · grind
  · exact ⟨j, by assumption, hj⟩

theorem full_iff (w : Fin n → Rat) :
    Full w ↔ (∀ i, 0 ≤ w i) ∧ ∃ i j, i ≠ j ∧ 0 < w i ∧ 0 < w j := by
  constructor
  · intro hw
    obtain ⟨i, hi⟩ := exists_pos_of_mass_pos hw.mass_pos
    obtain ⟨j, hji, hj⟩ := hw.other i
    exact ⟨hw.nonneg, i, j, Ne.symm hji, hi, hj⟩
  · rintro ⟨hw, i, j, hij, hi, hj⟩
    have hr : 0 < r w i := by have := le_r hw (Ne.symm hij); grind
    have := Rat.mul_pos hi hr
    have := weight_mul_r_le hw i
    exact ⟨hw, by grind⟩

/-- The omitted two diagonal squares leave a square of the remaining mass. -/
theorem delta_le_r_mul_r (h : ∀ i, 0 ≤ w i) {i j : Fin n} (hij : i ≠ j) :
    delta w ≤ r w i * r w j := by
  have hsq := le_r (w := fun j => w j * w j)
    (fun j => Rat.mul_nonneg (h j) (h j)) (Ne.symm hij)
  rw [r, mass] at hsq
  have hk := le_r h (Ne.symm hij)
  have hn : 0 ≤ r w i - w j := by grind
  have hs := Rat.mul_nonneg hn hn
  rw [r] at hs
  have hd := delta_double w
  rw [r, r]; grind

namespace Full

theorem a_pos (hw : Full w) : 0 < a w := by
  obtain ⟨i, _⟩ := exists_pos_of_mass_pos hw.mass_pos
  have := hw.r_pos i
  have := r_le_a w i
  grind

theorem exists_max (hw : Full w) : ∃ i, r w i = a w := peak_mem hw.a_pos

theorem b_pos (hw : Full w) : 0 < b w := by
  rw [b, Rat.div_def]; exact Rat.mul_pos hw.delta_pos (Rat.inv_pos.mpr hw.a_pos)

theorem ab (hw : Full w) : a w * b w = delta w := by
  rw [b, Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt hw.a_pos)]

theorem mass_le (hw : Full w) : mass w ≤ a w + b w := by
  obtain ⟨i, hi⟩ := hw.exists_max
  have k := weight_mul_r_le hw.nonneg i
  rw [hi, ← hw.ab, Rat.mul_comm (a w)] at k
  have := Rat.le_of_mul_le_mul_right k hw.a_pos
  rw [r] at hi; grind

theorem b_le_div (hw : Full w) (i : Fin n) : b w ≤ delta w / r w i := by
  apply Rat.le_of_mul_le_mul_right _ (hw.r_pos i)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (hw.r_pos i)), ← hw.ab, Rat.mul_comm (b w)]
  exact Rat.mul_le_mul_of_nonneg_right (r_le_a w i) (Rat.le_of_lt hw.b_pos)

theorem delta_le_r_mul_a (hw : Full w) (i : Fin n) : delta w ≤ r w i * a w := by
  obtain ⟨j,hji,_⟩ := hw.other i
  exact Rat.le_trans (delta_le_r_mul_r hw.nonneg (Ne.symm hji))
    (Rat.mul_le_mul_of_nonneg_left (r_le_a w j) (Rat.le_of_lt (hw.r_pos i)))

theorem div_le_a (hw : Full w) (i : Fin n) : delta w / r w i ≤ a w := by
  apply Rat.le_of_mul_le_mul_right _ (hw.r_pos i)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (hw.r_pos i)), Rat.mul_comm]
  exact hw.delta_le_r_mul_a i

theorem b_le_a (hw : Full w) : b w ≤ a w := by
  obtain ⟨i, _⟩ := hw.exists_max
  exact Rat.le_trans (hw.b_le_div i) (hw.div_le_a i)

end Full

#print axioms full_iff
#print axioms Full.mass_le
#print axioms Full.div_le_a

end CCV.Four
