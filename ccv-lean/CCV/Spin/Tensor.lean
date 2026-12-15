import CCV.Spin.TensorRep
import CCV.Ball.Linear

namespace CCV.Spin.Tensor

open CCV.Ball

variable {n : Nat}

/-- The grading involution on the two summands. -/
def sign (u : Tensor n) : Tensor n := ⟨u.fst, smulV (-1) u.snd⟩

theorem sign_sign (u : Tensor n) : sign (sign u) = u := by
  apply ext
  · rfl
  · funext p
    change -1 * (-1 * u.snd p) = u.snd p
    grind

theorem sign_sa : SA (sign (n := n)) := by
  intro u v
  simp only [ip_def, sign, ip_smul_right, ip_smul_left]

theorem ip_sign (u v : Tensor n) : ip (sign u) (sign v) = ip u v := by
  rw [sign_sa, sign_sign]

theorem N_sign (u : Tensor n) : N (sign u) = N u := ip_sign u u

theorem sign_add (u v : Tensor n) : sign (addV u v) = addV (sign u) (sign v) := by
  apply ext
  · rfl
  · funext p
    exact Rat.mul_add (-1) (u.snd p) (v.snd p)

theorem sign_sub (u v : Tensor n) : sign (subV u v) = subV (sign u) (sign v) := by
  apply ext
  · rfl
  · funext p
    change -1 * (u.snd p - v.snd p) = -1 * u.snd p - -1 * v.snd p
    grind

theorem sign_smul (r : Rat) (u : Tensor n) : sign (smulV r u) = smulV r (sign u) := by
  apply ext
  · rfl
  · funext p
    change -1 * (r * u.snd p) = r * (-1 * u.snd p)
    grind

def hatCongruence (n : Nat) : Congruence (Tensor n) (Tensor n) where
  map := sign
  adj := sign
  map_add := sign_add
  map_sub := sign_sub
  pairing := sign_sa

theorem sign_W_sign (z : Z n) (u : Tensor n) :
    sign (W z (sign u)) = W (Four.scale (-1) z) u := by
  simp only [sign, W, Half.gamma_smul, Half.gamma_scale]

variable (hn : 2 ≤ n)

theorem op_hat (A : Mat n) (u : Tensor n) :
    (concrete hn).op (hat A) u = sign ((concrete hn).op A (sign u)) := by
  have hz : (hat A).z = Four.scale (-1) A.z := by
    funext i
    change -A.z i = -1 * A.z i
    grind
  change addV (smulV A.a u) (W (hat A).z u) = sign (addV (smulV A.a (sign u)) (W A.z (sign u)))
  rw [sign_add, sign_smul, sign_sign, sign_W_sign, hz]

theorem q_hat (A : Mat n) (u : Tensor n) :
    q ((concrete hn).op (hat A)) u = q ((concrete hn).op A) (sign u) := by
  rw [q, op_hat, sign_sa]
  rfl

/-- In particular, the linear part of duality is a one-parent row. -/
theorem weightedRow_hat (r : Rat) (A : Mat n) :
    weightedRow [()] (fun _ => r) (W := fun _ => Tensor n) (fun _ => hatCongruence n)
      (fun _ => (concrete hn).op A) = scaleOp r ((concrete hn).op (hat A)) := by
  funext u
  apply ext_ip hn
  intro t
  rw [ip_weightedRow_cons, ip_weightedRow_nil, Rat.add_zero, scaleOp, ip_smul_right,
    op_hat, sign_sa]
  rfl

theorem pd_hat_iff (A : Mat n) : (concrete hn).PD (hat A) ↔ (concrete hn).PD A := by
  constructor
  · intro h u hu
    simpa only [q_hat, sign_sign] using h (sign u) (by rwa [N_sign])
  · intro h u hu
    rw [q_hat]
    exact h (sign u) (by rwa [N_sign])

theorem le_hat_iff (A D : Mat n) :
    (concrete hn).LE (hat A) (hat D) ↔ (concrete hn).LE A D := by
  constructor
  · intro h u
    simpa only [q_hat, sign_sign] using h (sign u)
  · intro h u
    rw [q_hat, q_hat]
    exact h (sign u)

theorem B_hat (l : Rat) (A T : Mat n) (u v : Tensor n) :
    B l ((concrete hn).op (hat A)) ((concrete hn).op (hat T)) u v =
      B l ((concrete hn).op A) ((concrete hn).op T) (sign u) (sign v) := by
  rw [B, B, q_hat, q_hat, sign_add, sign_sub, op_hat, sign_sa]

theorem inBall_hat_iff (l : Rat) (A T : Mat n) :
    InBall l ((concrete hn).op (hat A)) ((concrete hn).op (hat T)) ↔
      InBall l ((concrete hn).op A) ((concrete hn).op T) := by
  constructor
  · intro h u v
    simpa only [B_hat, sign_sign] using h (sign u) (sign v)
  · intro h u v
    rw [B_hat]
    exact h (sign u) (sign v)

#print axioms ip_sign
#print axioms hatCongruence
#print axioms op_hat
#print axioms weightedRow_hat
#print axioms pd_hat_iff
#print axioms le_hat_iff
#print axioms inBall_hat_iff

end CCV.Spin.Tensor
