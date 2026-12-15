import CCV.Spin.ConeMix
import CCV.Spin.Pseudo

namespace CCV.SeedCursor
open Spin

variable {n : Nat}

/-- Candidate headers can have coincident labels, in which case the raw sum is singular. -/
theorem det_pack (hn : 2 ≤ n) (i j : Fin n) :
    det (add (P i) (P j)) = if i = j then 0 else Four.sigma n := by
  split
  next h =>
    subst j
    have h2 : add (P i) (P i) = scl 2 (P i) := by
      apply Mat.ext
      · simp only [add, scl]; grind
      · intro k; simp only [add, scl, Four.plus, Four.scale]; grind
    rw [h2, det_scl, det_P hn, Rat.mul_zero]
  next h => simpa only [scl_one, Rat.mul_one] using det_pack_P hn h 1 1

theorem det_shift_pack (hn : 2 ≤ n) (i j : Fin n) :
    det (add (add (P i) (P j)) (scalar 1)) = 3 + (if i = j then 0 else Four.sigma n) := by
  rw [← det_pack hn]
  have ha : (add (P i) (P j)).a = 1 := by change (1/2 : Rat) + 1/2 = 1; grind
  generalize add (P i) (P j) = A at ha ⊢
  simp only [det, add, scalar, ha, dot_plus_left, dot_plus_right, dot_zero_left, dot_zero_right]
  grind

theorem det_shift_pack_pos (hn : 2 ≤ n) (i j : Fin n) :
    0 < det (add (add (P i) (P j)) (scalar 1)) := by
  rw [det_shift_pack hn]
  have := Four.sigma_pos hn
  split <;> grind

#print axioms det_pack
#print axioms det_shift_pack
#print axioms det_shift_pack_pos

end CCV.SeedCursor
