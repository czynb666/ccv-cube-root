import Init
import CCV.Variance.Basic

namespace CCV.Variance

private theorem twice_product (a b : Nat) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  have aux (x y : Nat) (h : x ≤ y) : 2 * (x * y) ≤ x ^ 2 + y ^ 2 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.pow_two, Nat.two_mul, Nat.mul_add, Nat.add_mul, Nat.mul_comm d x]
    omega
  rcases Nat.le_total a b with h | h
  · exact aux a b h
  · rw [Nat.mul_comm a b, Nat.add_comm]
    exact aux b a h

/-- The slack is the square of `s*b - (s*a + t)` over the integers.
    The balance equation lets both sides stay in the naturals. -/
private theorem square_step {a b p q : Nat} (bal : b + p = a + q) (s t : Nat) :
    s ^ 2 * b ^ 2 + 2 * (s ^ 2 * (b * p)) + 2 * (s * t * q) ≤
      s ^ 2 * a ^ 2 + 2 * (s ^ 2 * (b * q)) + 2 * (s * t * p) + t ^ 2 := by
  have prod := twice_product (s * b) (s * a + t)
  have hb := congrArg (fun x => s ^ 2 * b * x) bal
  have ht := congrArg (fun x => s * t * x) bal
  simp only [Nat.pow_two, Nat.two_mul, Nat.mul_add, Nat.add_mul] at prod hb ht ⊢
  simp only [Nat.mul_left_comm, Nat.mul_comm] at prod hb ht ⊢
  omega

variable {H J g : Nat → Nat}

private theorem balance (h : History H) (j : History J) (c : Contact H J g) (i : Nat) :
    r J (i+1) + rise H J i = r H (i+1) + rise H J (i+1) := by
  have hm := h.mono i
  have jm := j.mono i
  have left := c.grows i
  have right := c.grows (i+1)
  simp only [r, rise, Nat.add_sub_cancel]
  omega

/-- Turn the former boundary into one interior gap charge. -/
private theorem move_boundary (c : Contact H J g) (k : Nat) :
    cost H J g 1 (k-1) + r J k * rise H J k ≤
      cost H J g 1 k + r J (k+1) * rise H J k := by
  cases k with
  | zero => simp [r]
  | succ i =>
    have recCost : cost H J g 1 (i+1) = cost H J g 1 i + rise H J (i+1) * g (i+1) := by
      simp only [cost, sum1, Nat.pow_one]
    rw [Nat.add_sub_cancel, recCost]
    by_cases inc : H (i+1) < J (i+1)
    · have bound := Nat.mul_le_mul_right (rise H J (i+1)) (c.gap (i+1) (Nat.succ_pos i) inc)
      rw [Nat.add_mul, Nat.mul_comm (g (i+1))] at bound
      omega
    · have hz : rise H J (i+1) = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_lt inc)
      simp [hz]

/-- Summation by parts with a free scale and shift. The shift term
    telescopes separately, so only the last rise survives. -/
private theorem scaled_parts (h : History H) (j : History J) (c : Contact H J g)
    (s t k : Nat) :
    s ^ 2 * sq J k + 2 * (s * t * rise H J k) ≤
      s ^ 2 * sq H k + 2 * (s ^ 2 * cost H J g 1 (k-1)) +
        2 * (s ^ 2 * (r J k * rise H J k)) + k * t ^ 2 := by
  induction k with
  | zero => simp [sq, cost, sum1, rise, h.zero, j.zero]
  | succ k ih =>
    have step := square_step (balance h j c k) s t
    have mid := Nat.mul_le_mul_left (s ^ 2) (move_boundary c k)
    rw [Nat.mul_add, Nat.mul_add] at mid
    have next (F : Nat → Nat) : sq F (k+1) = sq F k + r F (k+1) ^ 2 := rfl
    rw [next, next, Nat.add_sub_cancel, Nat.succ_mul k (t ^ 2), Nat.mul_add, Nat.mul_add]
    omega

theorem sq_step (h : History H) (j : History J) (c : Contact H J g) (k : Nat) :
    sq J k ≤ sq H k + 2 * cost H J g 1 (k-1) + 2 * r J k * rise H J k := by
  simpa [Nat.mul_assoc] using scaled_parts h j c 1 0 k

private theorem last_term (c : Contact H J g) (k : Nat) (hk : 0 < k) :
    H k ^ 2 + 2 * (k * (r J k * rise H J k)) ≤ J k ^ 2 + rise H J k ^ 2 := by
  by_cases inc : H k < J k
  · have avg := Nat.mul_le_mul_right (rise H J k) (c.avg k hk inc)
    rw [Nat.mul_assoc] at avg
    have splitJ : H k + rise H J k = J k := Nat.add_sub_of_le (c.grows k)
    rw [← splitJ] at avg ⊢
    simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_comm (rise H J k) (H k)] at avg ⊢
    omega
  · have eq := Nat.le_antisymm (c.grows k) (Nat.le_of_not_lt inc)
    simp [rise, eq]

/-- Taking scale `k` and shift `rise H J k` recovers exactly the extra
    square needed to absorb the last term without truncating variance. -/
theorem var_step (h : History H) (j : History J) (c : Contact H J g) (k : Nat) :
    k * sq J k + H k ^ 2 ≤ k * sq H k + J k ^ 2 + 2*k*cost H J g 1 (k-1) := by
  by_cases hk : 0 < k
  · have parts := scaled_parts h j c k (rise H J k) k
    have last := Nat.mul_le_mul_left k (last_term c k hk)
    apply Nat.le_of_mul_le_mul_left _ hk
    simp only [Nat.pow_two, Nat.two_mul, Nat.mul_add, Nat.add_mul] at parts last ⊢
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at parts last ⊢
    omega
  · have hz : k = 0 := by omega
    simp [hz, h.zero, j.zero]

#print axioms sq_step
#print axioms var_step

end CCV.Variance
