import CCV.MixedCoefficients.Matrix

namespace CCV.MixedCoefficients
open CCV.MixedSeries CCV.Spin

variable {n b c : Nat}

theorem good_dot {f g : Fin n → Fraction} {x y : Z n}
    (hx : ∀ i, Good b (f i) (x i)) (hy : ∀ i, Good c (g i) (y i)) :
    Good (dotBits n b c) (fdot f g) (Spin.dot x y) := by
  rw [Spin.dot, Spin.d_eq]
  exact ((Good.nat n).div ((Good.nat n).sub (Good.one 0))).mul
    (good_sum fun i => (hx i).mul (hy i))

variable {A : FMat n} {x : Mat n}

theorem MGood.det (ha : MGood b A x) : Good (detBits n b) (mdet A) (Spin.det x) :=
  (ha.a.mul ha.a).sub (good_dot ha.z ha.z)

theorem MGood.inv (ha : MGood b A x) : MGood (invBits n b) (minv A) (Spin.inv x) :=
  ha.hat.scl ha.det.inv

#print axioms good_dot
#print axioms MGood.det
#print axioms MGood.inv

end CCV.MixedCoefficients
