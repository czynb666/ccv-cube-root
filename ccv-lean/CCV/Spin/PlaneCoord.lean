import CCV.Spin.Base

namespace CCV.Spin

variable {n : Nat}

theorem dot_comm (x y : Z n) : dot x y = dot y x := by
  unfold dot
  rw [show (fun i => x i * y i) = (fun i => y i * x i) from funext fun _ => Rat.mul_comm ..]

theorem dot_plus_left (x y z : Z n) :
    dot (Four.plus x y) z = dot x z + dot y z := by
  simp only [dot, Four.plus, Rat.add_mul, Four.sum_add, Rat.mul_add]

theorem dot_plus_right (x y z : Z n) :
    dot x (Four.plus y z) = dot x y + dot x z := by
  rw [dot_comm, dot_plus_left, dot_comm y, dot_comm z]

theorem dot_scale_left (t : Rat) (x y : Z n) :
    dot (Four.scale t x) y = t * dot x y := by
  simp only [dot, Four.scale, Rat.mul_assoc, Four.sum_mul]
  grind

theorem dot_scale_right (t : Rat) (x y : Z n) :
    dot x (Four.scale t y) = t * dot x y := by
  rw [dot_comm, dot_scale_left, dot_comm y]

theorem dot_sub_right (x y z : Z n) :
    dot x (fun i => y i - z i) = dot x y - dot x z := by
  have e : (fun i => x i * (y i - z i)) = (fun i => x i * y i - x i * z i) := by
    funext i; grind
  unfold dot
  rw [e, Four.sum_sub]
  grind

theorem dot_sub_left (x y z : Z n) :
    dot (fun i => x i - y i) z = dot x z - dot y z := by
  rw [dot_comm, dot_sub_right, dot_comm z x, dot_comm z y]

theorem dot_zero_right (x : Z n) : dot x (fun _ => 0) = 0 := by
  simp only [dot, Rat.mul_zero, Four.sum_const]

theorem dot_zero_left (x : Z n) : dot (fun _ => 0) x = 0 := by
  rw [dot_comm, dot_zero_right]

private theorem neg_scale (x : Z n) : (fun i => -x i) = Four.scale (-1) x := by
  funext i; unfold Four.scale; grind

theorem dot_neg_right (x y : Z n) : dot x (fun i => -y i) = -dot x y := by
  rw [neg_scale, dot_scale_right]; grind

theorem dot_neg_left (x y : Z n) : dot (fun i => -x i) y = -dot x y := by
  rw [dot_comm, dot_neg_right, dot_comm y]

theorem normal_symm (i j : Fin n) : normal i j = normal j i := by
  by_cases h : i = j
  · rw [h]
  · simp only [normal, Four.spike, ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem sum_normal (i : Fin n) : Four.sum (normal i) = 0 := by
  have hn : (n : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt i.isLt))
  unfold normal
  rw [Four.sum_sub, Four.sum_spike, Four.sum_const, Rat.mul_comm, Rat.div_mul_cancel hn,
    Rat.sub_self]

theorem sum_normal_coord (j : Fin n) : Four.sum (fun i => normal i j) = 0 := by
  rw [show (fun i => normal i j) = normal j from funext fun i => normal_symm i j]
  exact sum_normal j

private theorem normal_eval (i : Fin n) (z : Z n) :
    Four.sum (fun j => normal i j * z j) = z i - 1 / (n : Rat) * Four.sum z := by
  have e : (fun j => normal i j * z j) =
      (fun j => Four.spike i (z i) j - 1 / (n : Rat) * z j) := by
    funext j
    by_cases h : j = i
    · subst j; simp only [normal, Four.spike]; grind
    · simp only [normal, Four.spike, ite_eq_right h]; grind
  rw [e, Four.sum_sub, Four.sum_spike, Four.sum_mul]

theorem dot_normal (i : Fin n) (z : Z n) :
    dot (normal i) z = d n * (z i - 1 / (n : Rat) * Four.sum z) := by
  rw [dot, normal_eval]

theorem dot_normal_of_sum_zero (i : Fin n) {z : Z n} (hz : Four.sum z = 0) :
    dot (normal i) z = d n * z i := by
  rw [dot_normal, hz, Rat.mul_zero]; grind

theorem sum_normal_expansion (j : Fin n) {z : Z n} (hz : Four.sum z = 0) :
    Four.sum (fun i => z i * normal i j) = z j := by
  have e : (fun i => z i * normal i j) = (fun i => normal j i * z i) := by
    funext i; rw [normal_symm, Rat.mul_comm]
  rw [e, normal_eval, hz, Rat.mul_zero]; grind

private theorem d_frac (hn : 2 ≤ n) : d n * (1 / (n : Rat)) = 1 / ((n : Rat) - 1) := by
  have h := Rat.mul_inv_cancel (n : Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega)))
  simp only [d_eq, Rat.div_def]
  grind

private theorem d_split (hn : 2 ≤ n) : d n = 1 + 1 / ((n : Rat) - 1) := by
  have h := Four.uniform_mass_sigma n 1
  rw [Four.uniform_mass_eq hn, Rat.mul_one] at h
  exact h.symm

theorem dot_normal_self (hn : 2 ≤ n) (i : Fin n) : dot (normal i) (normal i) = 1 := by
  rw [dot_normal_of_sum_zero i (sum_normal i), normal, Four.spike, ite_eq_left rfl]
  have := d_split hn
  have := d_frac hn
  grind

theorem dot_normal_ne (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    dot (normal i) (normal j) = -(1 / ((n : Rat) - 1)) := by
  rw [dot_normal_of_sum_zero i (sum_normal j), normal, Four.spike, ite_eq_right hij]
  have := d_frac hn
  grind

theorem dot_normal_angle (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    dot (normal i) (normal j) = 1 - 2 * Four.sigma n := by
  rw [dot_normal_ne hn hij, ← d, d_split hn]
  grind

theorem centered_scalar (t : Rat) : Centered (n := n) (scalar t) := by
  simp only [Centered, scalar, Four.sum_const, Rat.mul_zero]

theorem centered_G (i : Fin n) : Centered (G i) := sum_normal i

variable {A B : Mat n}

theorem Centered.add (ha : Centered A) (hb : Centered B) : Centered (add A B) := by
  change Four.sum (fun i => A.z i + B.z i) = 0
  rw [Four.sum_add, ha, hb, Rat.add_zero]

theorem Centered.sub (ha : Centered A) (hb : Centered B) : Centered (sub A B) := by
  change Four.sum (fun i => A.z i - B.z i) = 0
  rw [Four.sum_sub, ha, hb, Rat.sub_self]

theorem Centered.scl (ha : Centered A) (t : Rat) : Centered (scl t A) := by
  change Four.sum (fun i => t * A.z i) = 0
  rw [Four.sum_mul, ha, Rat.mul_zero]

theorem Centered.hat (ha : Centered A) : Centered (hat A) := by
  change Four.sum (fun i => -A.z i) = 0
  rw [neg_scale]
  exact ha.scl (-1)

theorem centered_P (i : Fin n) : Centered (P i) := (centered_G i).scl (1/2)

theorem centered_Q (i : Fin n) : Centered (Q i) := (centered_P i).hat

theorem Centered.inv (ha : Centered A) : Centered (inv A) := ha.hat.scl _

theorem Centered.jordan (ha : Centered A) (hb : Centered B) : Centered (jordan A B) :=
  (hb.scl A.a).add (ha.scl B.a)

theorem Centered.compress (ha : Centered A) (hb : Centered B) : Centered (compress A B) :=
  ((ha.jordan (ha.jordan hb)).scl 2).sub ((ha.jordan ha).jordan hb)

theorem ellP_centered (i : Fin n) (ha : Centered A) : ellP i A = A.a + d n * A.z i := by
  rw [ellP, dot_normal_of_sum_zero i ha]

theorem ellQ_centered (i : Fin n) (ha : Centered A) : ellQ i A = A.a - d n * A.z i := by
  rw [ellQ, dot_normal_of_sum_zero i ha]

#print axioms sum_normal
#print axioms sum_normal_coord
#print axioms sum_normal_expansion
#print axioms dot_normal_self
#print axioms dot_normal_ne
#print axioms dot_normal_angle
#print axioms Centered.inv
#print axioms Centered.jordan
#print axioms Centered.compress
#print axioms ellP_centered
#print axioms ellQ_centered

end CCV.Spin
