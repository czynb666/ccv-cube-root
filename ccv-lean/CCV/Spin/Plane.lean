import CCV.Spin.PlaneCompress
import CCV.Spin.PlaneReadout

namespace CCV.Spin

variable {n : Nat}

private theorem half_two : 1 / (2 : Rat) * 2 = 1 := Rat.div_mul_cancel (by decide)

theorem jordan_G (i j : Fin n) :
    jordan (G i) (G j) = scalar (dot (normal i) (normal j)) := by
  apply Mat.ext
  · simp only [jordan, G, scalar, Rat.zero_mul, Rat.zero_add]
  · intro k; simp only [jordan, G, scalar, Rat.zero_mul, Rat.zero_add]

theorem G_sq (hn : 2 ≤ n) (i : Fin n) : jordan (G i) (G i) = scalar 1 := by
  rw [jordan_G, dot_normal_self hn]

theorem P_eq (i : Fin n) : P i = scl (1/2) (add (scalar 1) (G i)) := by
  apply Mat.ext
  · simp only [P, scl, add, scalar, G, Rat.add_zero, Rat.mul_one]
  · intro j; simp only [P, scl, add, scalar, G, Four.scale, Four.plus, Rat.zero_add]

theorem hat_P (i : Fin n) : hat (P i) = Q i := rfl

theorem hat_Q (i : Fin n) : hat (Q i) = P i := by
  apply Mat.ext
  · rfl
  · intro j; simp only [Q, hat]; grind

theorem compl_P (i : Fin n) : sub (scalar 1) (P i) = Q i := by
  apply Mat.ext
  · simp only [sub, scalar, P, Q, hat]; have := half_two; grind
  · intro j; simp only [sub, scalar, Q, hat]; grind

theorem compl_Q (i : Fin n) : sub (scalar 1) (Q i) = P i := by
  rw [← compl_P]
  apply Mat.ext
  · simp only [sub]; grind
  · intro j; simp only [sub]; grind

theorem P_add_Q (i : Fin n) : add (P i) (Q i) = scalar 1 := by
  rw [← compl_P]
  apply Mat.ext
  · simp only [add, sub]; grind
  · intro j; simp only [add, sub, Four.plus]; grind

theorem compress_P_I (hn : 2 ≤ n) (i : Fin n) : compress (P i) (scalar 1) = P i := by
  rw [compress_P hn, ellP_scalar]
  exact Mat.ext (Rat.one_mul _) (fun j => Rat.one_mul _)

theorem compress_Q_I (hn : 2 ≤ n) (i : Fin n) : compress (Q i) (scalar 1) = Q i := by
  rw [compress_Q hn, ellQ_scalar]
  exact Mat.ext (Rat.one_mul _) (fun j => Rat.one_mul _)

theorem P_sq (hn : 2 ≤ n) (i : Fin n) : jordan (P i) (P i) = P i := by
  rw [← compress_I, compress_P_I hn]

theorem Q_sq (hn : 2 ≤ n) (i : Fin n) : jordan (Q i) (Q i) = Q i := by
  rw [← compress_I, compress_Q_I hn]

theorem jordan_P_Q (hn : 2 ≤ n) (i : Fin n) : jordan (P i) (Q i) = scalar 0 := by
  apply Mat.ext
  · simp only [jordan, Q, hat, scalar, dot_neg_right]
    have h := det_P hn i
    unfold det at h
    grind
  · intro j; simp only [jordan, Q, hat, scalar]; grind

theorem ellP_P (hn : 2 ≤ n) (i : Fin n) : ellP i (P i) = 1 := by
  simp only [ellP, P, dot_scale_right, dot_normal_self hn]
  have := half_two; grind

theorem ellQ_P (hn : 2 ≤ n) (i : Fin n) : ellQ i (P i) = 0 := by
  simp only [ellQ, P, dot_scale_right, dot_normal_self hn, Rat.mul_one, Rat.sub_self]

theorem ellP_Q (hn : 2 ≤ n) (i : Fin n) : ellP i (Q i) = 0 := by
  rw [Q, ellP_hat, ellQ_P hn]

theorem ellQ_Q (hn : 2 ≤ n) (i : Fin n) : ellQ i (Q i) = 1 := by
  rw [Q, ellQ_hat, ellP_P hn]

theorem compress_P_Q_self (hn : 2 ≤ n) (i : Fin n) : compress (P i) (Q i) = scalar 0 := by
  rw [compress_P hn, ellP_Q hn]
  exact Mat.ext (Rat.zero_mul _) (fun j => Rat.zero_mul _)

theorem compress_Q_P_self (hn : 2 ≤ n) (i : Fin n) : compress (Q i) (P i) = scalar 0 := by
  rw [compress_Q hn, ellQ_P hn]
  exact Mat.ext (Rat.zero_mul _) (fun j => Rat.zero_mul _)

variable {i j : Fin n}

theorem G_add_sq (hn : 2 ≤ n) (hij : i ≠ j) :
    jordan (add (G i) (G j)) (add (G i) (G j)) = scalar (4 * (1 - Four.sigma n)) := by
  apply Mat.ext
  · simp only [jordan, add, G, scalar, dot_plus_left, dot_plus_right, dot_normal_self hn,
      dot_normal_angle hn hij, dot_normal_angle hn (Ne.symm hij)]
    grind
  · intro k; simp only [jordan, add, G, scalar, Rat.zero_add, Rat.zero_mul]

theorem P_sub_P_sq (hn : 2 ≤ n) (hij : i ≠ j) :
    jordan (sub (P i) (P j)) (sub (P i) (P j)) = scalar (Four.sigma n) := by
  apply Mat.ext
  · simp only [jordan, sub, P, scalar, dot_sub_left, dot_sub_right, dot_scale_left,
      dot_scale_right, dot_normal_self hn, dot_normal_angle hn hij,
      dot_normal_angle hn (Ne.symm hij)]
    have := half_two; grind
  · intro k; simp only [jordan, sub, P, scalar, Rat.sub_self, Rat.zero_mul, Rat.zero_add]

theorem ellP_P_ne (hn : 2 ≤ n) (hij : i ≠ j) : ellP i (P j) = 1 - Four.sigma n := by
  simp only [ellP, P, dot_scale_right, dot_normal_angle hn hij]
  have := half_two; grind

theorem ellQ_P_ne (hn : 2 ≤ n) (hij : i ≠ j) : ellQ i (P j) = Four.sigma n := by
  simp only [ellQ, P, dot_scale_right, dot_normal_angle hn hij]
  have := half_two; grind

theorem ellP_Q_ne (hn : 2 ≤ n) (hij : i ≠ j) : ellP i (Q j) = Four.sigma n := by
  rw [Q, ellP_hat, ellQ_P_ne hn hij]

theorem ellQ_Q_ne (hn : 2 ≤ n) (hij : i ≠ j) : ellQ i (Q j) = 1 - Four.sigma n := by
  rw [Q, ellQ_hat, ellP_P_ne hn hij]

theorem compress_P_Q (hn : 2 ≤ n) (hij : i ≠ j) :
    compress (P i) (Q j) = scl (Four.sigma n) (P i) := by
  rw [compress_P hn, ellP_Q_ne hn hij]

theorem compress_Q_P (hn : 2 ≤ n) (hij : i ≠ j) :
    compress (Q i) (P j) = scl (Four.sigma n) (Q i) := by
  rw [compress_Q hn, ellQ_P_ne hn hij]

theorem half_lt_sigma (hn : 2 ≤ n) : 1/2 < Four.sigma n := by
  have h := Four.uniform_mass_sigma n 1
  rw [Four.uniform_mass_eq hn] at h
  have hp : 0 < 1 / ((n : Rat) - 1) := by
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.inv_pos.mpr (Four.charge_denom_pos hn)
  have := half_two
  grind

theorem ellP_separation (hn : 2 ≤ n) (hij : i ≠ j) :
    1/2 < ellP i (P i) - ellP i (P j) := by
  rw [ellP_P hn, ellP_P_ne hn hij]
  have := half_lt_sigma hn
  grind

theorem ellP_sub_P_ne (hn : 2 ≤ n) (hij : i ≠ j) :
    ellP i (sub (P i) (P j)) = Four.sigma n := by
  rw [ellP_sub, ellP_P hn, ellP_P_ne hn hij]
  grind

#print axioms G_sq
#print axioms G_add_sq
#print axioms P_sub_P_sq
#print axioms compl_P
#print axioms compl_Q
#print axioms P_sq
#print axioms Q_sq
#print axioms jordan_P_Q
#print axioms ellP_P
#print axioms ellQ_P
#print axioms ellQ_P_ne
#print axioms compress_P_Q
#print axioms compress_Q_P
#print axioms ellP_separation

end CCV.Spin
