import Init

namespace CCV.Variance

variable {M n D k j : Nat}

-- Clearing the coefficient with 80 lets the cubic bound apply without division.
private theorem cubicCoeff (hi : D ≤ 15360*M*(k*2^j)) (bad : (240*M)^3*n ≤ D^3) :
    600 * (2*k*(432*n*M^4)) ≤ (24*M)^2 * (D*k)^2 * 2^j := by
  have h : (240*M)^3*n ≤ D^2 * (15360*M*(k*2^j)) := by
    rw [Nat.pow_succ D 2] at bad
    exact Nat.le_trans bad (Nat.mul_le_mul_left _ hi)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 80 by decide)
  calc
    _ = (80 * 600 * 2 * 432) * (k*n*M^4) := by ac_rfl
    _ = 3 * ((240*M)^3*n) * (M*k) := by
      rw [show 80 * 600 * 2 * 432 = 3 * 240^3 by decide, Nat.mul_pow, Nat.pow_succ M 3]
      ac_rfl
    _ ≤ 3 * (D^2 * (15360*M*(k*2^j))) * (M*k) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    _ = (3 * 15360) * (D^2 * k^2 * M^2 * 2^j) := by
      rw [Nat.pow_two k, Nat.pow_two M]
      ac_rfl
    _ = _ := by
      rw [show 3 * 15360 = 80 * 24^2 by decide, Nat.mul_pow, Nat.mul_pow]
      ac_rfl

private theorem cubicScaled (hi : D ≤ 15360*M*(k*2^j)) (bad : (240*M)^3*n ≤ D^3) :
    600 * ((10^j)^2 * (2*k*(432*n*M^4)*(5^j)^3)) ≤
      (9^j*D*k)^2 * ((24*M*8^j)^2*5^j) := by
  calc
    _ = 600 * (2*k*(432*n*M^4)) * (10*10*5*5)^j * 5^j := by
      rw [Nat.pow_succ (5^j) 2]
      simp only [Nat.mul_pow, Nat.pow_two]
      ac_rfl
    _ ≤ (24*M)^2 * (D*k)^2 * 2^j * (10*10*5*5)^j * 5^j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (cubicCoeff hi bad))
    _ = (24*M)^2 * (D*k)^2 * (2*(10*10*5*5))^j * 5^j := by
      rw [Nat.mul_pow 2, Nat.mul_assoc _ (2^j)]
    _ ≤ (24*M)^2 * (D*k)^2 * (9*9*8*8)^j * 5^j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) j))
    _ = _ := by
      simp only [Nat.mul_pow, Nat.pow_two]
      ac_rfl

private theorem linearScaled (lo : 7680*M*(k*2^j) ≤ D) :
    320 * ((10^j)^2 * ((24*M*8^j)^3*D*k^3)) ≤
      (9^j*D*k)^2 * ((24*M*8^j)^2*5^j) := by
  have h : 320 * (24*M*8^j) * k * (10^j)^2 ≤ D * (9*9*5)^j := by
    calc
      _ = 7680*M*(k*2^j) * (4*10*10)^j := by
        rw [show (7680 : Nat) = 320*24 by decide, show (8 : Nat) = 2*4 by decide]
        simp only [Nat.mul_pow, Nat.pow_two]
        ac_rfl
      _ ≤ _ := Nat.mul_le_mul lo (Nat.pow_le_pow_left (by decide) j)
  calc
    _ = 320 * (24*M*8^j) * k * (10^j)^2 * ((24*M*8^j)^2 * D * k^2) := by
      rw [Nat.pow_succ (24*M*8^j) 2, Nat.pow_succ k 2]
      ac_rfl
    _ ≤ D * (9*9*5)^j * ((24*M*8^j)^2 * D * k^2) := Nat.mul_le_mul_right _ h
    _ = _ := by
      rw [Nat.mul_pow (9*9) 5, Nat.pow_two (9^j*D*k), Nat.mul_pow 9 9, Nat.pow_two k]
      ac_rfl

private theorem combineScaled {u v s : Nat} (hu : 600*u ≤ s) (hv : 320*v ≤ s) (hp : 0 < u) :
    196 * (u + v) < s := by omega

/-- One dyadic scale, with threshold numerator `24*M*8^j` and denominator `5^j`. -/
theorem scale_bound {M n D k j X : Nat} (hM : 0 < M) (hn : 0 < n) (hk : 2 ≤ k)
    (lo : 7680*M*(k*2^j) ≤ D) (hi : D ≤ 15360*M*(k*2^j))
    (bad : (240*M)^3*n ≤ D^3)
    (hx : X^2*((24*M*8^j)^2*5^j) ≤ 2*k*(432*n*M^4)*(5^j)^3 + (24*M*8^j)^3*D*k^3) :
    14*10^j*X ≤ 9^j*D*k := by
  have hp : 0 < (10^j)^2 * (2*k*(432*n*M^4)*(5^j)^3) := by
    have hk' : 0 < k := Nat.lt_of_lt_of_le (by decide) hk
    repeat' first | apply Nat.mul_pos | apply Nat.pow_pos | assumption | decide
  have hs := combineScaled (cubicScaled hi bad) (linearScaled lo) hp
  rw [← Nat.mul_add] at hs
  apply Nat.le_of_lt
  apply Nat.lt_of_not_ge
  intro h
  apply Nat.not_le_of_gt hs
  calc
    _ ≤ (14*10^j*X)^2 * ((24*M*8^j)^2*5^j) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)
    _ = 196 * ((10^j)^2 * (X^2*((24*M*8^j)^2*5^j))) := by
      rw [Nat.mul_pow, Nat.mul_pow, show (14 : Nat)^2 = 196 by decide]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left 196 (Nat.mul_le_mul_left _ hx)

#print axioms scale_bound

end CCV.Variance
