import CCV.Spin.TensorHalf

namespace CCV.Spin.Half

open CCV.Ball

variable {n : Nat}

def tail (z : Z (n+1)) : Z n := fun i => z i.succ

private theorem sum_succ (w : Z (n+1)) : Four.sum w = w 0 + Four.sum (tail w) := by
  unfold Four.sum
  rw [List.finRange_succ, Four.sumOn]
  congr 1
  induction List.finRange n with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons, Four.sumOn, Four.sumOn, ih]
    rfl

/-- First tensor block: X exchanges the two parts and Z negates the second. -/
def gamma : {n : Nat} → Z n → Half n → Half n
  | 0, _, _ => zero 0
  | _+1, z, u =>
    join (addV (gamma (tail z) (part false u)) (smulV (z 0) (part true u)))
         (subV (smulV (z 0) (part false u)) (gamma (tail z) (part true u)))

theorem part_gamma_false (z : Z (n+1)) (u : Half (n+1)) :
    part false (gamma z u) = addV (gamma (tail z) (part false u)) (smulV (z 0) (part true u)) := rfl

theorem part_gamma_true (z : Z (n+1)) (u : Half (n+1)) :
    part true (gamma z u) = subV (smulV (z 0) (part false u)) (gamma (tail z) (part true u)) := rfl

theorem gamma_sa (z : Z n) : SA (gamma z) := by
  induction n with
  | zero =>
    intro u v
    simp only [gamma, ip_zero, ip_zero_right]
  | succ n ih =>
    intro u v
    simp only [ip_succ, part_gamma_false, part_gamma_true, ip_add_right, ip_sub_right,
      ip_smul_right, ip_add_left, ip_sub_left, ip_smul_left]
    rw [ih (tail z) (part false u) (part false v), ih (tail z) (part true u) (part true v)]
    grind

theorem gamma_add (z y : Z n) (u : Half n) :
    gamma (Four.plus z y) u = addV (gamma z u) (gamma y u) := by
  induction n with
  | zero =>
    apply ext_ip
    intro t
    simp only [gamma, ip_add_right, ip_zero_right, Rat.add_zero]
  | succ n ih =>
    apply ext_ip
    intro t
    have ht : tail (Four.plus z y) = Four.plus (tail z) (tail y) := rfl
    rw [ip_add_right]
    simp only [ip_succ, part_gamma_false, part_gamma_true, ht, ih, ip_add_right,
      ip_sub_right, ip_smul_right, Four.plus]
    grind

theorem gamma_scale (r : Rat) (z : Z n) (u : Half n) :
    gamma (Four.scale r z) u = smulV r (gamma z u) := by
  induction n with
  | zero =>
    apply ext_ip
    intro t
    simp only [gamma, ip_smul_right, ip_zero_right, Rat.mul_zero]
  | succ n ih =>
    apply ext_ip
    intro t
    have ht : tail (Four.scale r z) = Four.scale r (tail z) := rfl
    rw [ip_smul_right]
    simp only [ip_succ, part_gamma_false, part_gamma_true, ht, ih, ip_add_right,
      ip_sub_right, ip_smul_right, Four.scale]
    grind

theorem gamma_smul (r : Rat) (z : Z n) (u : Half n) :
    gamma z (smulV r u) = smulV r (gamma z u) := by
  apply ext_ip
  intro t
  rw [gamma_sa z, ip_smul_right, ip_smul_right, gamma_sa z]

theorem gamma_zero (z : Z n) : gamma z (zero n) = zero n := by
  apply ext_ip
  intro t
  rw [gamma_sa z, ip_zero_right, ip_zero_right]

theorem gamma_diag (z : Z n) (p : Bits n) : ip (basis p) (gamma z (basis p)) = 0 := by
  induction p with
  | nil => exact ip_zero_right _
  | cons b p ih =>
    cases b <;> simp only [basis, ip_succ, part_gamma_false, part_gamma_true, part_false,
      part_true, ip_zero, ip_add_right, ip_sub_right, ip_smul_right, ip_zero_right, ih,
      Rat.mul_zero, Rat.add_zero, Rat.zero_add] <;> grind

/-- The two cross terms cancel by self-adjointness in the smaller tensor power. -/
theorem gamma_pair (z : Z n) (u v : Half n) :
    ip (gamma z u) (gamma z v) = Four.sum (fun i => z i * z i) * ip u v := by
  induction n with
  | zero =>
    have he : Four.sum (fun i => z i * z i) = 0 := rfl
    rw [he, Rat.zero_mul, gamma, ip_zero]
  | succ n ih =>
    rw [sum_succ, ip_succ, ip_succ u v]
    change _ = (z 0 * z 0 + Four.sum (fun i => tail z i * tail z i)) * _
    simp only [part_gamma_false, part_gamma_true, ip_add_left, ip_sub_left, ip_smul_left,
      ip_add_right, ip_sub_right, ip_smul_right, ih]
    rw [gamma_sa (tail z) (part false u) (part true v),
      gamma_sa (tail z) (part true u) (part false v)]
    grind

theorem gamma_square (z : Z n) (u : Half n) :
    gamma z (gamma z u) = smulV (Four.sum (fun i => z i * z i)) u := by
  apply ext_ip
  intro t
  rw [gamma_sa z, gamma_pair, ip_smul_right]

#print axioms gamma_sa
#print axioms gamma_diag
#print axioms gamma_square

end CCV.Spin.Half
