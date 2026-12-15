import Init

namespace CCV.Variance

private theorem leastDyadic {M D : Nat} (hM : 0 < M) :
    ∃ a : Nat, D ≤ 15360*M*2^a ∧ ∀ b < a, 15360*M*2^b < D := by
  have upper : ∃ n : Nat, D ≤ 15360*M*2^n := by
    exact ⟨D, Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.le_mul_of_pos_left _ (by omega : 0 < 15360*M))⟩
  obtain ⟨n, hn⟩ := upper
  induction n with
  | zero => exact ⟨0, hn, by intro b hb; omega⟩
  | succ n ih =>
    by_cases h : D ≤ 15360*M*2^n
    · exact ih h
    · refine ⟨n+1, hn, ?_⟩
      intro b hb
      exact Nat.lt_of_le_of_lt
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ hb)))
        (Nat.lt_of_not_ge h)

-- At half rank the tail contributes nine parts; the current gap adds one.
private theorem dyadicDouble {t r x u v : Nat}
    (tail : 14 * (t*10*x) ≤ 14 * (t*10*u) + 10 * (r*9*x))
    (gap : 14*t*(2*u - v) ≤ r*(2*x)) :
    14 * (t*(2*x)) ≤ 14 * (t*v) + 10 * (r*(2*x)) := by
  rw [Nat.mul_right_comm t 10 x, Nat.mul_right_comm t 10 u, Nat.mul_right_comm r 9 x] at tail
  rw [Nat.mul_assoc 14, Nat.mul_sub, Nat.mul_left_comm t 2, Nat.mul_left_comm r 2] at gap
  rw [Nat.mul_left_comm t 2, Nat.mul_left_comm r 2]
  omega

private theorem dyadicTelescope {H : Nat → Nat} {D q : Nat} (he : D = H 1)
    (step : ∀ s j : Nat, 0 < s → 2*s*2^j = q →
      14*10^j*(2*H s - H (2*s)) ≤ 9^j*D*(2*s))
    (n j : Nat) (eq : 2^n*2^j = q) :
    14 * (10^j * (D*2^n)) ≤ 14 * (10^j * H (2^n)) + 10 * (9^j * (D*2^n)) := by
  induction n generalizing j with
  | zero =>
    rw [Nat.pow_zero, Nat.mul_one, he]
    exact Nat.le_add_right _ _
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^n) 2] at eq ⊢
    have tail := ih (j+1) (by rw [Nat.pow_succ, ← eq]; ac_rfl)
    have gap := step (2^n) j (Nat.two_pow_pos n) eq
    rw [Nat.pow_succ 10, Nat.pow_succ 9] at tail
    rw [Nat.mul_assoc (9^j), Nat.mul_left_comm D 2] at gap
    rw [Nat.mul_left_comm D 2]
    exact dyadicDouble tail gap

/-- The initial mean bound and the even-rank gap bounds contradict `D = H 1 > 0`. -/
theorem dyadic_false {H : Nat → Nat} {M D : Nat} (hM : 0 < M) (hd : 0 < D) (he : D = H 1)
    (base : ∀ q : Nat, 0 < q → D ≤ 15360*M*q → 4*H q ≤ D*q)
    (step : ∀ s j : Nat, 0 < s → 7680*M*(2*s*2^j) ≤ D → D ≤ 15360*M*(2*s*2^j) →
      14*10^j*(2*H s - H (2*s)) ≤ 9^j*D*(2*s)) : False := by
  obtain ⟨a, hi, hmin⟩ := leastDyadic (D := D) hM
  have start := base (2^a) (Nat.two_pow_pos a) hi
  cases a with
  | zero =>
    rw [Nat.pow_zero, Nat.mul_one] at start
    omega
  | succ a =>
    have lo : 7680*M*2^(a+1) < D := by
      calc
        _ = 15360*M*2^a := by
          rw [Nat.pow_succ, show 15360 = 7680*2 from rfl]
          ac_rfl
        _ < D := hmin a (Nat.lt_succ_self a)
    have bound := dyadicTelescope he (q := 2^(a+1))
      (fun s j hs eq => step s j hs (by rw [eq]; exact Nat.le_of_lt lo) (by rw [eq]; exact hi))
      (a+1) 0 (by rw [Nat.pow_zero, Nat.mul_one])
    simp only [Nat.pow_zero, Nat.one_mul] at bound
    have pos := Nat.mul_pos hd (Nat.two_pow_pos (a+1))
    omega

#print axioms dyadic_false

end CCV.Variance
