import Init
import CCV.Variance.Basic

namespace CCV.Variance

private theorem add_sq (x y : Nat) : (x + y)^2 = x^2 + 2*(x*y) + y^2 := by
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_comm y x]
  omega

-- Truncating a negative difference only decreases its square.
private theorem sub_sq_le (x y : Nat) : (x - y)^2 + 2*(x*y) ≤ x^2 + y^2 := by
  have exact_sq {a b : Nat} (h : b ≤ a) : (a - b)^2 + 2*(a*b) = a^2 + b^2 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, add_sq, Nat.add_mul, Nat.mul_comm d b, Nat.pow_two b]
    omega
  rcases Nat.le_total y x with h | h
  · exact Nat.le_of_eq (exact_sq h)
  · have he := exact_sq h
    rw [Nat.sub_eq_zero_of_le h, Nat.mul_comm x y]
    omega

-- On (a, a+n], carry the bound for every cross term along with Cauchy.
private theorem block_sq {H : Nat → Nat} (h : History H) (a n : Nat) :
    ∃ x q : Nat, H (a+n) = H a + x ∧ sq H (a+n) = sq H a + q ∧
      x^2 ≤ n*q ∧ ∀ t : Nat, 2*(x*t) ≤ q + n*t^2 := by
  induction n with
  | zero => exact ⟨0, 0, by simp⟩
  | succ n ih =>
    obtain ⟨x, q, hx, hq, hs, hc⟩ := ih
    let y := r H (a+n+1)
    refine ⟨x+y, q+y^2, ?_, ?_, ?_, ?_⟩
    · rw [← Nat.add_assoc (H a), ← hx]
      exact (Nat.add_sub_of_le (h.mono (a+n))).symm
    · rw [← Nat.add_assoc (sq H a), ← hq]
      rfl
    · have ht := hc y
      rw [add_sq, Nat.succ_mul n, Nat.mul_add]
      omega
    · intro t
      have ht := hc t
      have hy := sub_sq_le y t
      rw [Nat.add_mul, Nat.succ_mul n]
      omega

theorem sq_bound {H : Nat → Nat} (h : History H) (k : Nat) : H k ^ 2 ≤ k * sq H k := by
  obtain ⟨x, q, hx, hq, hs, _⟩ := block_sq h 0 k
  simp only [Nat.zero_add, h.zero, show sq H 0 = 0 from rfl] at hx hq
  rw [hx, hq]
  exact hs

theorem half_bound {H : Nat → Nat} (h : History H) (s : Nat) :
    (2 * H s - H (2*s)) ^ 2 + H (2*s) ^ 2 ≤ (2*s) * sq H (2*s) := by
  have hf := sq_bound h s
  obtain ⟨x, q, hx, hq, hs, _⟩ := block_sq h s s
  have hd := sub_sq_le (H s) x
  rw [Nat.two_mul s, hx, hq, Nat.two_mul (H s), Nat.add_sub_add_left, add_sq,
    Nat.add_mul, Nat.mul_add]
  omega

#print axioms sq_bound
#print axioms half_bound

end CCV.Variance
