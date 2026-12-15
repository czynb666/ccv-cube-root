import CCV.Variance.Bridge

namespace CCV.Variance

variable {H J g : Nat → Nat} {u v : Nat}

theorem sum1_zero (k : Nat) : sum1 (fun _ => 0) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sum1, ih]

theorem sq_zero (k : Nat) : sq (fun _ => 0) k = 0 := sum1_zero k

theorem sq_mono (H : Nat → Nat) {k l : Nat} (hkl : k ≤ l) : sq H k ≤ sq H l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  clear hkl
  induction d with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.le_trans ih (Nat.le_add_right (sq H (k+n)) (r H (k+n+1)^2))

/-- A bounded table needs no fixed common length with the other tables. -/
theorem History.flat (h : History H) (k : Nat) : ∃ l, k ≤ l ∧ r H l = 0 := by
  obtain ⟨b, hb⟩ := h.finite
  have aux (n : Nat) : (∃ l, k ≤ l ∧ r H l = 0) ∨ n ≤ H (k+n) := by
    induction n with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ n ih =>
      rcases ih with done | high
      · exact Or.inl done
      by_cases e : r H (k+n+1) = 0
      · exact Or.inl ⟨k+n+1, by omega, e⟩
      · simp only [r, Nat.add_sub_cancel] at e
        exact Or.inr (show n+1 ≤ H (k+n+1) by omega)
  rcases aux (b+1) with done | high
  · exact done
  · exact absurd (Nat.le_trans high (hb _)) (Nat.not_succ_le_self b)

/-- At an unchanged rank the previous neighbor can only increase. -/
theorem Run.avg (h : Run H u v) (i : Nat) : i * r H i ≤ H i := by
  induction h with
  | start => simp [r]
  | @step H J u v a b old s ih =>
    obtain ⟨g, c, _, _⟩ := s.localCost
    by_cases e : H i = J i
    · have le : r J i ≤ r H i := by
        have := c.grows (i-1)
        unfold r
        omega
      exact Nat.le_trans (Nat.mul_le_mul_left i le) (Nat.le_trans ih (Nat.le_of_eq e))
    · have pos : 0 < i := by
        apply Nat.pos_of_ne_zero
        intro hi
        rw [hi, old.history.zero, s.next.zero] at e
        exact e rfl
      exact c.avg i pos (Nat.lt_of_le_of_ne (c.grows _) e)

/-- Record means are nonincreasing even when the record sequence is not concave. -/
theorem Run.mean_anti (h : Run H u v) {i j : Nat} (hij : i ≤ j) : i * H j ≤ j * H i := by
  by_cases hi : i = 0
  · simp [hi]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have hp : 0 < i+d := by omega
    have av := h.avg (i+d+1)
    have split : H (i+d) + r H (i+d+1) = H (i+d+1) := by
      rw [r, Nat.add_sub_cancel, Nat.add_sub_of_le (h.history.mono _)]
    rw [Nat.succ_mul (i+d)] at av
    have le : (i+d) * r H (i+d+1) ≤ H (i+d) := by omega
    have inc : i * r H (i+d+1) ≤ H i := by
      apply Nat.le_of_mul_le_mul_left _ hp
      rw [Nat.mul_left_comm (i+d) i]
      exact Nat.le_trans (Nat.mul_le_mul_left _ le) ih
    change i * H (i+d+1) ≤ (i+d+1) * H i
    rw [← split, Nat.mul_add, Nat.succ_mul (i+d)]
    exact Nat.add_le_add ih inc

theorem Run.linear (h : Run H u v) (i : Nat) : H i ≤ i * H 1 := by
  cases i with
  | zero => simp [h.history.zero]
  | succ i => simpa only [Nat.one_mul] using h.mean_anti (Nat.succ_pos i)

theorem Run.half_exact (h : Run H u v) (s : Nat) :
    (2 * H s - H (2*s)) + H (2*s) = 2 * H s := by
  by_cases hs : 0 < s
  · apply Nat.sub_add_cancel
    apply Nat.le_of_mul_le_mul_left _ hs
    exact Nat.le_trans (h.mean_anti (by omega : s ≤ 2*s)) (Nat.le_of_eq (by ac_rfl))
  · simp [show s = 0 by omega, h.history.zero]

theorem Run.mass (h : Run H u v) (k : Nat) : 2 * sum1 H (k-1) ≤ H 1 * k^2 := by
  have tri (t : Nat) : 2 * sum1 H t ≤ t * (t+1) * H 1 := by
    induction t with
    | zero => simp [sum1]
    | succ t ih =>
      have next := h.linear (t+1)
      rw [sum1, Nat.mul_succ, Nat.succ_mul t (t+1), Nat.add_mul, Nat.add_mul]
      omega
  cases k with
  | zero => simp [sum1]
  | succ t =>
    rw [Nat.add_sub_cancel, Nat.pow_two, Nat.mul_comm (H 1)]
    exact Nat.le_trans (tri t) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _)))

theorem Contact.sum_rise (c : Contact H J g) (k : Nat) :
    sum1 H k + sum1 (rise H J) k = sum1 J k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have := c.grows (k+1)
    rw [sum1, sum1, sum1, rise]
    omega

#print axioms History.flat
#print axioms Run.mean_anti
#print axioms Run.half_exact
#print axioms Run.mass

end CCV.Variance
