import CCV.Spin.PlaneCoord

namespace CCV.Spin

variable {n : Nat}

private theorem dot_jordan (x : Z n) (A B : Mat n) :
    dot x (jordan A B).z = A.a * dot x B.z + B.a * dot x A.z := by
  change dot x (Four.plus (Four.scale A.a B.z) (Four.scale B.a A.z)) = _
  rw [dot_plus_right, dot_scale_right, dot_scale_right]

/-- The quadratic representation in spin coordinates. No rank or centering
    assumption is needed; the second term vanishes for the atom projections. -/
theorem compress_eq (S A : Mat n) : compress S A =
    sub (scl (2 * (S.a * A.a + dot S.z A.z)) S) (scl (det S) (hat A)) := by
  apply Mat.ext
  · change 2 * (S.a * (S.a * A.a + dot S.z A.z) + dot S.z (jordan S A).z) -
        ((S.a * S.a + dot S.z S.z) * A.a + dot (jordan S S).z A.z) =
      2 * (S.a * A.a + dot S.z A.z) * S.a - det S * A.a
    rw [dot_jordan, dot_comm (jordan S S).z, dot_jordan, dot_comm A.z, det]
    grind
  · intro i
    simp only [compress, sub, scl, Four.scale, jordan, hat, det]
    grind

theorem compress_add (S A B : Mat n) :
    compress S (add A B) = add (compress S A) (compress S B) := by
  rw [compress_eq, compress_eq S A, compress_eq S B]
  apply Mat.ext
  · simp only [add, sub, scl, hat, dot_plus_right]; grind
  · intro i; simp only [add, sub, scl, hat, dot_plus_right, Four.plus, Four.scale]; grind

theorem compress_scl (t : Rat) (S A : Mat n) : compress S (scl t A) = scl t (compress S A) := by
  rw [compress_eq, compress_eq S A]
  apply Mat.ext
  · simp only [sub, scl, hat, dot_scale_right]; grind
  · intro i; simp only [sub, scl, hat, dot_scale_right, Four.scale]; grind

theorem compress_one (A : Mat n) : compress (scalar 1) A = A := by
  rw [compress_eq]
  apply Mat.ext
  · simp only [sub, scl, scalar, hat, det, dot_zero_left]; grind
  · intro i; simp only [sub, scl, scalar, hat, det, Four.scale, dot_zero_left]; grind

theorem compress_zero (A : Mat n) : compress (scalar 0) A = scalar 0 := by
  rw [compress_eq]
  apply Mat.ext
  · simp only [sub, scl, scalar, hat, det, dot_zero_left]; grind
  · intro i; simp only [sub, scl, scalar, hat, det, Four.scale, dot_zero_left]; grind

theorem compress_I (S : Mat n) : compress S (scalar 1) = jordan S S := by
  rw [compress_eq]
  apply Mat.ext
  · simp only [sub, scl, scalar, hat, det, dot_zero_right, jordan]; grind
  · intro i; simp only [sub, scl, scalar, hat, Four.scale, dot_zero_right, jordan]; grind

theorem compress_of_det_zero {S : Mat n} (hs : det S = 0) (A : Mat n) :
    compress S A = scl (2 * (S.a * A.a + dot S.z A.z)) S := by
  rw [compress_eq, hs]
  apply Mat.ext
  · simp only [sub, scl, Rat.zero_mul]; grind
  · intro i; simp only [sub, scl, Four.scale, Rat.zero_mul]; grind

theorem det_P (hn : 2 ≤ n) (i : Fin n) : det (P i) = 0 := by
  simp only [det, P, dot_scale_left, dot_scale_right, dot_normal_self hn, Rat.mul_one,
    Rat.sub_self]

theorem det_Q (hn : 2 ≤ n) (i : Fin n) : det (Q i) = 0 := by
  simp only [det, Q, hat, dot_neg_left, dot_neg_right, P, dot_scale_left, dot_scale_right,
    dot_normal_self hn]
  grind

theorem compress_P (hn : 2 ≤ n) (i : Fin n) (A : Mat n) :
    compress (P i) A = scl (ellP i A) (P i) := by
  rw [compress_of_det_zero (det_P hn i)]
  congr 1
  simp only [P, dot_scale_left, ellP]
  have : 1 / (2 : Rat) * 2 = 1 := Rat.div_mul_cancel (by decide)
  grind

theorem compress_Q (hn : 2 ≤ n) (i : Fin n) (A : Mat n) :
    compress (Q i) A = scl (ellQ i A) (Q i) := by
  rw [compress_of_det_zero (det_Q hn i)]
  congr 1
  simp only [Q, hat, P, dot_neg_left, dot_scale_left, ellQ]
  have : 1 / (2 : Rat) * 2 = 1 := Rat.div_mul_cancel (by decide)
  grind

#print axioms compress_eq
#print axioms compress_add
#print axioms compress_scl
#print axioms compress_I
#print axioms det_P
#print axioms det_Q
#print axioms compress_P
#print axioms compress_Q

end CCV.Spin
