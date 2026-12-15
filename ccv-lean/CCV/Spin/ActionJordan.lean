import CCV.Spin.ActionLinear

namespace CCV.Spin

open CCV.Ball

variable {n : Nat} {V : Type} [Space V] (R : Rep n V)

private theorem dot_plus_square (z y : Z n) :
    dot (Four.plus z y) (Four.plus z y) = dot z z + 2 * dot z y + dot y y := by
  have e : (fun i => Four.plus z y i * Four.plus z y i) =
      fun i => z i * z i + 2 * (z i * y i) + y i * y i := by
    funext i
    unfold Four.plus
    grind
  unfold dot
  rw [e, Four.sum_add, Four.sum_add, Four.sum_mul]
  grind

theorem Rep.ip_W_self (z : Z n) (t u : V) :
    ip (R.W z t) (R.W z u) = dot z z * ip t u := by
  rw [← R.sa, R.square, ip_smul_right]

/-- Polarize in the coordinate argument, with both test vectors arbitrary. -/
theorem Rep.ip_clifford (z y : Z n) (t u : V) :
    ip (R.W z t) (R.W y u) + ip (R.W y t) (R.W z u) = 2 * dot z y * ip t u := by
  have h := R.ip_W_self (Four.plus z y) t u
  simp only [R.add, ip_add_left, ip_add_right, R.ip_W_self, dot_plus_square] at h
  grind

theorem Rep.clifford (z y : Z n) (u : V) :
    addV (R.W z (R.W y u)) (R.W y (R.W z u)) = smulV (2 * dot z y) u := by
  apply R.ext
  intro t
  rw [ip_add_right, R.sa z t, R.sa y t, ip_smul_right, R.ip_clifford]

theorem Rep.op_jordan (A B : Mat n) (u : V) :
    R.op (jordan A B) u =
      smulV (1/2) (addV (R.op A (R.op B u)) (R.op B (R.op A u))) := by
  have hz : (jordan A B).z = Four.plus (Four.scale A.a B.z) (Four.scale B.a A.z) := rfl
  have ha : (jordan A B).a = A.a * B.a + dot A.z B.z := rfl
  apply R.ext
  intro t
  rw [ip_smul_right, ip_add_right, R.op_sa A t, R.op_sa B t]
  simp only [op, hz, ha, R.add, R.smul, ip_add_left, ip_add_right, ip_smul_left,
    ip_smul_right, R.sa A.z t u, R.sa B.z t u]
  have h := R.ip_clifford A.z B.z t u
  grind

theorem Rep.op_jordan_self (A : Mat n) (u : V) :
    R.op (jordan A A) u = R.op A (R.op A u) := by
  apply R.ext
  intro t
  rw [R.op_jordan, ip_smul_right, ip_add_right]
  grind

theorem Rep.q_jordan (A B : Mat n) (u : V) :
    q (R.op (jordan A B)) u = ip (R.op A u) (R.op B u) := by
  rw [q, R.op_jordan, ip_smul_right, ip_add_right, R.op_sa A u, R.op_sa B u,
    ip_symm (R.op B u)]
  grind

/-- The quadratic Jordan representation is literal operator composition, even
    when the two factors do not commute and the outside factor is singular. -/
theorem Rep.op_compress (S A : Mat n) (u : V) :
    R.op (compress S A) u = R.op S (R.op A (R.op S u)) := by
  apply R.ext
  intro t
  simp only [compress, R.op_sub, R.op_scl, R.op_jordan, R.op_smulV, R.op_addV,
    ip_sub_right, ip_smul_right, ip_add_right]
  grind

theorem Rep.q_compress (S A : Mat n) (u : V) :
    q (R.op (compress S A)) u = q (R.op A) (R.op S u) := by
  rw [q, R.op_compress, R.op_sa S]; rfl

theorem Rep.op_mul_hat (A : Mat n) (u : V) :
    R.op A (R.op (hat A) u) = smulV (det A) u := by
  apply R.ext
  intro t
  rw [R.op_sa A, R.op_hat]
  simp only [op, ip_add_left, ip_sub_right, ip_smul_left, ip_smul_right,
    R.ip_W_self, R.sa A.z t u, det]
  grind

theorem Rep.op_hat_mul (A : Mat n) (u : V) :
    R.op (hat A) (R.op A u) = smulV (det A) u := by
  apply R.ext
  intro t
  rw [R.op_sa (hat A), R.op_sa A, R.op_mul_hat, ip_smul_left, ip_smul_right]

theorem Rep.inv_pair {A : Mat n} (h : det A ≠ 0) : InvPair (R.op A) (R.op (inv A)) := by
  have cancel (u : V) : smulV (det A)⁻¹ (smulV (det A) u) = u := by
    apply R.ext
    intro t
    rw [ip_smul_right, ip_smul_right, ← Rat.mul_assoc, Rat.mul_comm (det A)⁻¹,
      Rat.mul_inv_cancel _ h, Rat.one_mul]
  constructor <;> intro u
  · rw [inv, R.op_scl, R.op_smulV, R.op_mul_hat, cancel]
  · rw [inv, R.op_scl, R.op_hat_mul, cancel]

#print axioms Rep.clifford
#print axioms Rep.op_jordan
#print axioms Rep.q_jordan
#print axioms Rep.op_compress
#print axioms Rep.q_compress
#print axioms Rep.op_mul_hat
#print axioms Rep.op_hat_mul
#print axioms Rep.inv_pair

end CCV.Spin
