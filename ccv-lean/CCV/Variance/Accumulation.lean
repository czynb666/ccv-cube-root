import CCV.Variance.Records
import CCV.Variance.Interpolate
import CCV.Variance.Parts
import CCV.Variance.Halves

namespace CCV.Variance

variable {H J g : Nat → Nat} {u v a b : Nat}

/-- In this normalization a half-mean difference is compared to V/k^2. -/
def variance (H : Nat → Nat) (k : Nat) := k * sq H k - H k ^ 2

theorem variance_exact (h : History H) (k : Nat) :
    variance H k + H k ^ 2 = k * sq H k := Nat.sub_add_cancel (sq_bound h k)

theorem half_le_variance (h : History H) (s : Nat) :
    (2 * H s - H (2*s)) ^ 2 ≤ variance H (2*s) := by
  have := half_bound h s
  rw [← variance_exact h] at this
  omega

/-- Extend the cutoff only in the current step, so its boundary vanishes. -/
theorem Run.sq_le (h : Run H u v) (k : Nat) : sq H k ≤ 2*u := by
  induction h generalizing k with
  | start => simp [sq_zero]
  | @step H J u v a b old s ih =>
    obtain ⟨g, c, first, _⟩ := s.localCost
    obtain ⟨l, hkl, flat⟩ := s.next.flat k
    have bound := sq_step old.history s.next c l
    rw [flat, Nat.mul_zero, Nat.zero_mul] at bound
    have := first (l-1)
    have := ih l
    exact Nat.le_trans (sq_mono J hkl) (by omega)

theorem Step.variance_le (s : Step H J a b) (h : History H) (A B k : Nat) :
    variance J k * (A^2*B) ≤ variance H k * (A^2*B) +
      (2*k*b*B^3 + 2*k*sum1 (rise H J) (k-1)*A^3) := by
  obtain ⟨g, c, _, third⟩ := s.localCost
  have inc : variance J k ≤ variance H k + 2*k*cost H J g 1 (k-1) := by
    have v := var_step h s.next c k
    rw [← variance_exact h, ← variance_exact s.next] at v
    omega
  have interp := Nat.le_trans (cost_interpolate H J g A B (k-1))
    (Nat.add_le_add_right (Nat.mul_le_mul_right (B^3) (third (k-1))) _)
  calc
    _ ≤ (variance H k + 2*k*cost H J g 1 (k-1)) * (A^2*B) := Nat.mul_le_mul_right _ inc
    _ = variance H k * (A^2*B) + 2*k*(cost H J g 1 (k-1) * (A^2*B)) := by
      rw [Nat.add_mul, Nat.mul_assoc (2*k)]
    _ ≤ variance H k * (A^2*B) + 2*k*(b*B^3 + sum1 (rise H J) (k-1)*A^3) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ interp) _
    _ = _ := by rw [Nat.mul_add (2*k), ← Nat.mul_assoc (2*k), ← Nat.mul_assoc (2*k)]

/-- The linear part telescopes in time separately at each rank below k. -/
theorem Run.variance_sum (h : Run H u v) (A B k : Nat) :
    variance H k * (A^2*B) ≤ 2*k*v*B^3 + 2*k*sum1 H (k-1)*A^3 := by
  induction h with
  | start => simp [variance, sq_zero, sum1_zero]
  | @step H J u v a b old s ih =>
    have inc := s.variance_le old.history A B k
    obtain ⟨g, c, _, _⟩ := s.localCost
    rw [← c.sum_rise, Nat.mul_add (2*k), Nat.mul_add (2*k), Nat.add_mul, Nat.add_mul]
    omega

theorem Run.variance_le (h : Run H u v) (A B k : Nat) :
    variance H k * (A^2*B) ≤ 2*k*v*B^3 + A^3*H 1*k^3 := by
  apply Nat.le_trans (h.variance_sum A B k)
  apply Nat.add_le_add_left
  calc
    _ = k*(2*sum1 H (k-1))*A^3 := by ac_rfl
    _ ≤ k*(H 1*k^2)*A^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (h.mass k))
    _ = _ := by rw [Nat.pow_succ k 2]; ac_rfl

#print axioms variance_exact
#print axioms Run.sq_le
#print axioms Step.variance_le
#print axioms Run.variance_le

end CCV.Variance
