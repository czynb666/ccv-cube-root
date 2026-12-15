import CCV.MixedTensor.Core

namespace CCV.MixedTensor

open CCV.Spin CCV.Slots
open CCV.Series (rs)

variable {n k L : Nat}

-- The two divisors in linv depend only on p, even on the singular branch.
private theorem linv_add (p X Y : Mat n) :
    linv p (add X Y) = add (linv p X) (linv p Y) := by
  apply Mat.ext
  · simp only [linv, add, dot_plus_right, Rat.div_def]; grind
  · intro i; simp only [linv, add, dot_plus_right, Four.plus, Rat.div_def]; grind

private theorem linv_scl (p X : Mat n) (t : Rat) :
    linv p (scl t X) = scl t (linv p X) := by
  apply Mat.ext
  · simp only [linv, scl, dot_scale_right, Rat.div_def]; grind
  · intro i; simp only [linv, scl, dot_scale_right, Four.scale, Rat.div_def]; grind

private theorem solve_lin (p : Mat (k+1)) (c : Nat) :
    Lin (fun X => coord (linv p (scl (-1) X)) c) := by
  constructor
  · intro X Y; rw [Spin.Mixed.scl_add, linv_add, coord_add]
  · intro t X; rw [scl_scl, Rat.mul_comm (-1) t, ← scl_scl, linv_scl, coord_scl]

theorem kernel_right (p H : Mat (k+1)) (c : Nat) :
    Lin (fun V => coord (kernel p H V) c) := by
  constructor
  · intro X Y; unfold kernel; rw [Solve.right_add]; exact (solve_lin p c).add ..
  · intro t X; unfold kernel; rw [Solve.right_scl]; exact (solve_lin p c).scl ..

theorem kernel_left (p V : Mat (k+1)) (c : Nat) :
    Lin (fun H => coord (kernel p H V) c) := by
  simpa only [kernel, Solve.comm V] using kernel_right p V c

private theorem lin_matSum (f : Mat n → Rat) (hf : Lin f) (F : Nat → Mat n) (t : Nat) :
    f (Recip.matSum F t) = f (F 0) + rs t (fun d => f (F (d+1))) := by
  induction t with
  | zero => rw [Recip.matSum, Series.rs_zero, Rat.add_zero]
  | succ t ih => rw [Recip.matSum, hf.add, ih, Series.rs_succ, Rat.add_assoc]

/-- The head uses the exact old parent inverse. Only positive orders of b
    enter the convolution. -/
theorem rhs_split (a b : Table L k) (t c : Nat) :
    coord (Table.rhs a b t) c =
      coord (kernel (a.coeff 0) (a.coeff (t+1)) (inv (a.coeff 0))) c +
      rs t (fun d => coord (kernel (a.coeff 0) (a.coeff (t-d)) (b.coeff (d+1))) c) := by
  unfold Table.rhs kernel
  rw [lin_matSum _ (solve_lin (a.coeff 0) c)]
  simp only [Nat.sub_zero, ite_true, Nat.succ_ne_zero, ite_false, Nat.succ_sub_succ_eq_sub]

#print axioms kernel_left
#print axioms kernel_right
#print axioms rhs_split

end CCV.MixedTensor
