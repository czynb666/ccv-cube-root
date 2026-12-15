import CCV.Spin.Action
import CCV.Spin.Plane

namespace CCV.Spin

open CCV.Ball

variable {n : Nat} {A B : Mat n}

theorem scalar_inj {a b : Rat} (h : scalar (n := n) a = scalar b) : a = b := congrArg Mat.a h

theorem scl_scalar (r t : Rat) : scl (n := n) r (scalar t) = scalar (r * t) :=
  Mat.ext rfl (fun _ => Rat.mul_zero _)

theorem add_scalar (r t : Rat) : add (n := n) (scalar r) (scalar t) = scalar (r + t) :=
  Mat.ext rfl (fun _ => Rat.add_zero _)

theorem sub_scalar (r t : Rat) : sub (n := n) (scalar r) (scalar t) = scalar (r - t) :=
  Mat.ext rfl (fun _ => Rat.sub_self)

theorem scl_one (A : Mat n) : scl 1 A = A := Mat.ext (Rat.one_mul _) (fun _ => Rat.one_mul _)

theorem scl_scl (r t : Rat) (A : Mat n) : scl r (scl t A) = scl (r * t) A :=
  Mat.ext (Rat.mul_assoc ..).symm (fun _ => (Rat.mul_assoc ..).symm)

theorem det_scalar (r : Rat) : det (n := n) (scalar r) = r * r := by
  simp only [det, scalar, dot_zero_left]; grind

theorem det_scl (t : Rat) (A : Mat n) : det (scl t A) = t * t * det A := by
  simp only [det, scl, dot_scale_left, dot_scale_right]; grind

theorem det_hat (A : Mat n) : det (hat A) = det A := by
  simp only [det, hat, dot_neg_left, dot_neg_right]; grind

theorem hat_scalar (r : Rat) : hat (n := n) (scalar r) = scalar r := by
  apply Mat.ext rfl; intro i; simp only [scalar, hat]

theorem inv_scalar (x : Rat) : inv (n := n) (scalar x) = scalar x⁻¹ := by
  rw [inv, det_scalar, hat_scalar, scl_scalar, Rat.inv_mul_rev]
  by_cases h : x = 0
  · subst x; congr 1; decide +kernel
  · rw [Rat.mul_assoc, Rat.mul_comm x⁻¹ x, Rat.mul_inv_cancel _ h, Rat.mul_one]

theorem inv_one : inv (n := n) (scalar 1) = scalar 1 := by
  rw [inv_scalar, show (1 : Rat)⁻¹ = 1 by decide +kernel]

theorem det_inv (h : det A ≠ 0) : det (inv A) = (det A)⁻¹ := by
  rw [inv, det_scl, det_hat, Rat.mul_assoc, Rat.mul_comm (det A)⁻¹ (det A),
    Rat.mul_inv_cancel _ h, Rat.mul_one]

theorem inv_inv (h : det A ≠ 0) : inv (inv A) = A := by
  rw [inv, det_inv h, Rat.inv_inv]
  have := Rat.mul_inv_cancel _ h
  apply Mat.ext
  · simp only [inv, scl, hat]; grind
  · intro i; simp only [inv, scl, hat, Four.scale]; grind

theorem dot_definite (hn : 2 ≤ n) {z : Z n} (h : dot z z = 0) : ∀ i, z i = 0 := by
  have sq (x : Rat) (hx : x ≠ 0) : 0 < x * x := by
    by_cases hp : 0 < x
    · exact Rat.mul_pos hp hp
    · have hn' : 0 < -x := by grind
      have := Rat.mul_pos hn' hn'; grind
  have nn (i : Fin n) : 0 ≤ z i * z i := by
    by_cases hi : z i = 0
    · rw [hi, Rat.zero_mul]; exact Rat.le_refl
    · exact Rat.le_of_lt (sq _ hi)
  have hs : Four.sum (fun i => z i * z i) = 0 := by
    apply Rat.le_antisymm
    · apply Rat.le_of_mul_le_mul_left _ (d_pos hn)
      rw [Rat.mul_zero, ← dot, h]; exact Rat.le_refl
    · exact Four.sum_nonneg nn
  intro i
  have hi := Four.le_mass (w := fun j => z j * z j) nn i
  rw [Four.mass, hs] at hi
  by_cases he : z i = 0
  · exact he
  · have := sq _ he; grind

theorem singular_zero (hn : 2 ≤ n) (hd : det A = 0) (ha : A.a = 0) : A = scalar 0 := by
  apply Mat.ext ha
  apply dot_definite hn
  unfold det at hd; grind

/-- On the singular branch the quadratic equation reduces to A² = 2a A. -/
def pinv (A : Mat n) : Mat n :=
  if det A = 0 then scl ((2*A.a)⁻¹ * (2*A.a)⁻¹) A else inv A

theorem pinv_zero : pinv (n := n) (scalar 0) = scalar 0 := by
  rw [pinv, det_scalar, Rat.zero_mul, ite_eq_left rfl, scl_scalar, Rat.mul_zero]

theorem pinv_inv (h : det A ≠ 0) : pinv A = inv A := by rw [pinv, ite_eq_right h]

theorem pinv_pinv (hn : 2 ≤ n) (A : Mat n) : pinv (pinv A) = A := by
  by_cases hd : det A = 0
  · by_cases ha : A.a = 0
    · rw [singular_zero hn hd ha, pinv_zero, pinv_zero]
    have h : 2 * A.a ≠ 0 := by grind
    have ht := Rat.mul_inv_cancel _ h
    have hp : 2 * (pinv A).a = (2 * A.a)⁻¹ := by
      rw [pinv, ite_eq_left hd, scl]; grind
    have hs : det (pinv A) = 0 := by
      rw [pinv, ite_eq_left hd, det_scl, hd, Rat.mul_zero]
    rw [pinv, ite_eq_left hs, hp, Rat.inv_inv, pinv, ite_eq_left hd, scl_scl]
    rw [show 2 * A.a * (2 * A.a) * ((2 * A.a)⁻¹ * (2 * A.a)⁻¹) = 1 by grind, scl_one]
  · have hi : det (inv A) ≠ 0 := by
      rw [det_inv hd]; have := Rat.mul_inv_cancel _ hd; grind
    rw [pinv_inv hd, pinv_inv hi, inv_inv hd]

theorem pinv_atom (E : Mat n) (he : det E = 0) (ha : E.a = 1/2) (x : Rat) :
    pinv (scl x E) = scl x⁻¹ E := by
  rw [pinv, det_scl, he, Rat.mul_zero, ite_eq_left rfl,
    show 2 * (scl x E).a = x by simp only [scl, ha]; grind, scl_scl]
  by_cases h : x = 0
  · subst x; congr 1; decide +kernel
  rw [Rat.mul_assoc, Rat.mul_comm x⁻¹ x, Rat.mul_inv_cancel _ h, Rat.mul_one]

variable {V : Type} [Space V] (R : Rep n V)

theorem Rep.op_injective (hn : 2 ≤ n) : Function.Injective R.op := by
  intro X Y h
  have ha := R.q_f X
  rw [h, R.q_f] at ha
  have hd : det (sub X Y) = 0 := by
    have he := R.op_mul_hat (sub X Y) R.f
    have ht := congrArg (ip R.f) he
    rw [R.op_sub, h, ip_sub_right, Rat.sub_self, ip_smul_right, ← N, R.unit, Rat.mul_one] at ht
    exact ht.symm
  have hz := singular_zero hn hd (show X.a - Y.a = 0 by grind)
  apply Mat.ext ha.symm
  intro i
  have e : X.z i - Y.z i = 0 := congrArg (fun A => A.z i) hz
  grind

theorem Rep.singular_square (hd : det A = 0) (u : V) :
    R.op A (R.op A u) = smulV (2*A.a) (R.op A u) := by
  have e : jordan A A = scl (2*A.a) A := by
    apply Mat.ext
    · unfold det at hd; simp only [jordan, scl]; grind
    · intro i; simp only [jordan, scl, Four.scale]; grind
  rw [← R.op_jordan_self, e, R.op_scl]

theorem Rep.pinv_comm (A : Mat n) (u : V) :
    R.op A (R.op (pinv A) u) = R.op (pinv A) (R.op A u) := by
  by_cases hd : det A = 0
  · rw [pinv, ite_eq_left hd, R.op_scl, R.op_smulV, R.op_scl]
  · rw [pinv_inv hd, (R.inv_pair hd).1, (R.inv_pair hd).2]

theorem Rep.pinv_cancel (hn : 2 ≤ n) (A : Mat n) (u : V) :
    R.op A (R.op (pinv A) (R.op A u)) = R.op A u := by
  by_cases hd : det A = 0
  · by_cases ha : A.a = 0
    · rw [singular_zero hn hd ha, R.op_scalar, R.op_scalar]
      apply R.ext; intro t; simp only [ip_smul_right, Rat.zero_mul]
    have ht := Rat.mul_inv_cancel _ (by grind : 2 * A.a ≠ 0)
    rw [pinv, ite_eq_left hd, R.op_scl, R.op_smulV, R.singular_square hd u,
      R.op_smulV, R.singular_square hd]
    apply R.ext; intro t; simp only [ip_smul_right]; grind
  · rw [pinv_inv hd, (R.inv_pair hd).2]

#print axioms inv_inv
#print axioms pinv_pinv
#print axioms pinv_atom
#print axioms Rep.op_injective
#print axioms Rep.pinv_cancel

end CCV.Spin
