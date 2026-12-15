import CCV.Spin.Base

namespace CCV.Spin

open CCV.Ball

/-- Addresses of the standard tensor basis, with the first factor outermost. -/
inductive Bits : Nat → Type where
  | nil : Bits 0
  | cons {n : Nat} (b : Bool) (p : Bits n) : Bits (n+1)

def Bits.first : (n : Nat) → Bits n
  | 0 => .nil
  | n+1 => .cons false (.first n)

def Half (n : Nat) := Bits n → Rat

namespace Half

variable {n : Nat}

def part (b : Bool) (u : Half (n+1)) : Half n := fun p => u (.cons b p)

def join (u v : Half n) : Half (n+1)
  | .cons false p => u p
  | .cons true p => v p

theorem part_false (u v : Half n) : part false (join u v) = u := rfl
theorem part_true (u v : Half n) : part true (join u v) = v := rfl

def inner : {n : Nat} → Half n → Half n → Rat
  | 0, u, v => u .nil * v .nil
  | _+1, u, v => inner (part false u) (part false v) + inner (part true u) (part true v)

private theorem square_pos {x : Rat} (h : x ≠ 0) : 0 < x*x := by
  by_cases hp : 0 < x
  · exact Rat.mul_pos hp hp
  · have hn : 0 < -x := by grind
    have := Rat.mul_pos hn hn
    grind

instance (n : Nat) : Space (Half n) where
  addV x y := fun p => x p + y p
  subV x y := fun p => x p - y p
  smulV a x := fun p => a * x p
  ip := inner
  ip_symm x y := by
    induction n with
    | zero => exact Rat.mul_comm (x .nil) (y .nil)
    | succ n ih =>
      rw [inner, inner, ih (part false x), ih (part true x)]
  ip_add_left x y z := by
    induction n with
    | zero => exact Rat.add_mul (x .nil) (y .nil) (z .nil)
    | succ n ih =>
      simp only [inner]
      erw [ih (part false x) (part false y), ih (part true x) (part true y)]
      grind
  ip_sub_left x y z := by
    induction n with
    | zero =>
      change (x .nil - y .nil) * z .nil = x .nil * z .nil - y .nil * z .nil
      grind
    | succ n ih =>
      simp only [inner]
      erw [ih (part false x) (part false y), ih (part true x) (part true y)]
      grind
  ip_smul_left a x y := by
    induction n with
    | zero => exact Rat.mul_assoc a (x .nil) (y .nil)
    | succ n ih =>
      simp only [inner]
      erw [ih (part false x), ih (part true x), Rat.mul_add]
  ip_nonneg x := by
    induction n with
    | zero =>
      change 0 ≤ x .nil * x .nil
      by_cases h : x .nil = 0
      · rw [h, Rat.zero_mul]; exact Rat.le_refl
      · exact Rat.le_of_lt (square_pos h)
    | succ n ih =>
      rw [inner]
      have := ih (part false x)
      have := ih (part true x)
      grind

theorem ip_succ (u v : Half (n+1)) :
    ip u v = ip (part false u) (part false v) + ip (part true u) (part true v) := rfl

def zero (n : Nat) : Half n := fun _ => 0

theorem ip_zero (u : Half n) : ip (zero n) u = 0 := by
  have h : smulV 0 u = zero n := funext (fun p => Rat.zero_mul (u p))
  rw [← h, ip_smul_left, Rat.zero_mul]

theorem ip_zero_right (u : Half n) : ip u (zero n) = 0 := by rw [ip_symm, ip_zero]

def basis : {n : Nat} → Bits n → Half n
  | _, .nil => fun _ => 1
  | _, .cons false p => join (basis p) (zero _)
  | _, .cons true p => join (zero _) (basis p)

theorem ip_basis (p : Bits n) (u : Half n) : ip (basis p) u = u p := by
  induction p with
  | nil => exact Rat.one_mul (u .nil)
  | cons b p ih =>
    cases b <;> simp only [basis, ip_succ, part_false, part_true, ip_zero, ih,
      Rat.add_zero, Rat.zero_add] <;> rfl

theorem basis_self (p : Bits n) : basis p p = 1 := by
  induction p with
  | nil => rfl
  | cons b p ih => cases b <;> exact ih

theorem ext_ip {u v : Half n} (h : ∀ t, ip t u = ip t v) : u = v := by
  funext p
  simpa only [ip_basis] using h (basis p)

theorem N_pos_at (p : Bits n) {u : Half n} (h : u p ≠ 0) : 0 < N u := by
  induction p with
  | nil => exact square_pos h
  | cons b p ih =>
    rw [N, ip_succ]
    have hp := ih (u := part b u) h
    have hl := ip_nonneg (part false u)
    have hr := ip_nonneg (part true u)
    unfold N at hp
    cases b <;> grind

theorem eq_zero {u : Half n} (h : N u = 0) : u = zero n := by
  funext p
  change u p = 0
  by_cases hp : u p = 0
  · exact hp
  · exact False.elim (Rat.ne_of_gt (N_pos_at p hp) h)

#print axioms ip_basis
#print axioms eq_zero

end Half

end CCV.Spin
