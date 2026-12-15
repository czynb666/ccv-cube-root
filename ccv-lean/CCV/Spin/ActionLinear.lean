import CCV.Spin.Base

namespace CCV.Spin

open CCV.Ball

variable {n : Nat} {V : Type} [Space V] (R : Rep n V)

theorem Rep.op_sa (A : Mat n) : SA (R.op A) := by
  intro u v
  rw [op, op, ip_add_right, ip_add_left, ip_smul_right, ip_smul_left, R.sa]

theorem Rep.op_addV (A : Mat n) (u v : V) :
    R.op A (addV u v) = addV (R.op A u) (R.op A v) := by
  apply R.ext
  intro t
  rw [R.op_sa A, ip_add_right, ip_add_right, R.op_sa A t u, R.op_sa A t v]

theorem Rep.op_subV (A : Mat n) (u v : V) :
    R.op A (subV u v) = subV (R.op A u) (R.op A v) := by
  apply R.ext
  intro t
  rw [R.op_sa A, ip_sub_right, ip_sub_right, R.op_sa A t u, R.op_sa A t v]

theorem Rep.op_smulV (A : Mat n) (r : Rat) (u : V) :
    R.op A (smulV r u) = smulV r (R.op A u) := by
  apply R.ext
  intro t
  rw [R.op_sa A, ip_smul_right, ip_smul_right, R.op_sa A t u]

theorem Rep.op_scalar (r : Rat) (u : V) : R.op (scalar r) u = smulV r u := by
  have hz : (fun _ : Fin n => (0 : Rat)) = Four.scale 0 (fun _ => 0) := by
    funext i
    rw [Four.scale, Rat.zero_mul]
  apply R.ext
  intro t
  rw [op, scalar, ip_add_right, hz, R.smul, ip_smul_right 0, Rat.zero_mul, Rat.add_zero]

theorem Rep.op_one (u : V) : R.op (scalar 1) u = u := by
  apply R.ext
  intro t
  rw [R.op_scalar, ip_smul_right, Rat.one_mul]

theorem Rep.op_add (A B : Mat n) (u : V) :
    R.op (Spin.add A B) u = addV (R.op A u) (R.op B u) := by
  apply R.ext
  intro t
  simp only [op, Spin.add, R.add, ip_add_right, ip_smul_right]
  grind

theorem Rep.op_sub (A B : Mat n) (u : V) :
    R.op (sub A B) u = subV (R.op A u) (R.op B u) := by
  have hz : (sub A B).z = Four.plus A.z (Four.scale (-1) B.z) := by
    funext i
    simp only [sub, Four.plus, Four.scale]
    grind
  apply R.ext
  intro t
  simp only [op, hz, show (sub A B).a = A.a - B.a from rfl, R.add, R.smul,
    ip_sub_right, ip_add_right, ip_smul_right]
  grind

theorem Rep.op_scl (r : Rat) (A : Mat n) (u : V) :
    R.op (scl r A) u = smulV r (R.op A u) := by
  apply R.ext
  intro t
  simp only [op, scl, R.smul, ip_add_right, ip_smul_right]
  grind

theorem Rep.op_hat (A : Mat n) (u : V) :
    R.op (hat A) u = subV (smulV A.a u) (R.W A.z u) := by
  have hz : (hat A).z = Four.scale (-1) A.z := by
    funext i
    simp only [hat, Four.scale]
    grind
  apply R.ext
  intro t
  rw [op, hz, R.smul, ip_add_right, ip_sub_right, ip_smul_right (-1)]
  change ip t (smulV A.a u) + _ = _
  grind

theorem Rep.q_scalar (r : Rat) (u : V) : q (R.op (scalar r)) u = r * N u := by
  rw [q, R.op_scalar, ip_smul_right, N]

theorem Rep.q_add (A B : Mat n) (u : V) :
    q (R.op (Spin.add A B)) u = q (R.op A) u + q (R.op B) u := by
  rw [q, R.op_add, ip_add_right]; rfl

theorem Rep.q_sub (A B : Mat n) (u : V) :
    q (R.op (sub A B)) u = q (R.op A) u - q (R.op B) u := by
  rw [q, R.op_sub, ip_sub_right]; rfl

theorem Rep.q_scl (r : Rat) (A : Mat n) (u : V) :
    q (R.op (scl r A)) u = r * q (R.op A) u := by
  rw [q, R.op_scl, ip_smul_right]; rfl

theorem Rep.q_f (A : Mat n) : q (R.op A) R.f = A.a := by
  rw [q, op, ip_add_right, ip_smul_right, R.off, Rat.add_zero, ← N, R.unit, Rat.mul_one]

#print axioms Rep.op_sa
#print axioms Rep.op_addV
#print axioms Rep.op_subV
#print axioms Rep.op_smulV
#print axioms Rep.op_scalar
#print axioms Rep.op_add
#print axioms Rep.op_sub
#print axioms Rep.op_scl
#print axioms Rep.op_hat
#print axioms Rep.q_f

end CCV.Spin
