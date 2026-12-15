import Init

namespace CCV.Series

-- The finite row semantics match CCV.Ratio; no evaluations at an endpoint occur here.
abbrev Seq := Nat → Rat
abbrev Mat := Nat → Seq

def rs : Nat → Seq → Rat
  | 0, _ => 0
  | n+1, f => rs n f + f n

theorem rs_zero (f : Seq) : rs 0 f = 0 := rfl
theorem rs_succ (n : Nat) (f : Seq) : rs (n+1) f = rs n f + f n := rfl

theorem rs_congr {n : Nat} {f g : Seq} (h : ∀ i, i < n → f i = g i) :
    rs n f = rs n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rs_succ, rs_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem rs_add (n : Nat) (f g : Seq) :
    rs n (fun i => f i + g i) = rs n f + rs n g := by
  induction n with
  | zero => exact (Rat.add_zero _).symm
  | succ n ih =>
    rw [rs_succ, ih, rs_succ n f, rs_succ n g, Rat.add_assoc, ← Rat.add_assoc (rs n g),
      Rat.add_comm (rs n g) (f n), Rat.add_assoc, Rat.add_assoc]

theorem rs_mul (n : Nat) (a : Rat) (f : Seq) :
    rs n (fun i => a * f i) = a * rs n f := by
  induction n with
  | zero => exact (Rat.mul_zero _).symm
  | succ n ih => rw [rs_succ, ih, rs_succ n f, Rat.mul_add]

theorem rs_nonneg {n : Nat} {f : Seq} (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ rs n f := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    rw [rs_succ]
    apply Rat.le_trans (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)))
    simpa only [Rat.add_zero] using
      (Rat.add_le_add_left (c := rs n f)).mpr (h n (Nat.lt_succ_self n))

theorem rs_head (n : Nat) (f : Seq) : rs (n+1) f = f 0 + rs n (fun i => f (i+1)) := by
  induction n with
  | zero => rw [rs_succ, rs_zero, rs_zero, Rat.add_zero, Rat.zero_add]
  | succ n ih => rw [rs_succ (n+1), ih, rs_succ n, Rat.add_assoc]

def pos : Seq := fun k => if k = 0 ∨ k = 1 then 1 else 0
def neg : Seq := fun k => (-1 : Rat)^k
def mix (q x y : Rat) := q*x + (1-q)*y
def blend (q : Rat) (c d : Seq) : Seq := fun i => mix q (c i) (d i)
def poly (B : Nat) (c : Seq) := rs (B+1) (fun k => (1/8 : Rat)^k * c k)

def Recip (B : Nat) (c d : Seq) : Prop := d 0 = 1 ∧ ∀ n, n < B →
  d (n+1) = -c (n+1) - rs n (fun i => c (i+1) * d (n-i))

inductive Row where
  | plus
  | minus
  | inv (a : Nat)
  | avg (a b : Nat)

def Row.earlier (i : Nat) : Row → Prop
  | .plus | .minus => True
  | .inv a => a < i
  | .avg a b => a < i ∧ b < i

def Topo (m : Nat) (g : Nat → Row) : Prop := ∀ i, i < m → Row.earlier i (g i)

def Weights (m : Nat) (g : Nat → Row) (q : Seq) : Prop :=
  ∀ i, i < m → ∀ a b, g i = .avg a b → 0 ≤ q i ∧ q i ≤ 1

def Agree (B : Nat) (c d : Seq) : Prop := ∀ k, k ≤ B → c k = d k

def Equation (B : Nat) (c : Mat) (i : Nat) (w : Rat) : Row → Prop
  | .plus => Agree B (c i) pos
  | .minus => Agree B (c i) neg
  | .inv a => Recip B (c a) (c i)
  | .avg a b => Agree B (c i) (blend w (c a) (c b))

def Rows (B m : Nat) (g : Nat → Row) (q : Seq) (c : Mat) : Prop :=
  ∀ i, i < m → Equation B c i (q i) (g i)

def CoeffBound (B m : Nat) (c : Mat) : Prop := ∀ i, i < m → ∀ k, k ≤ B →
  -(2:Rat)^k ≤ c i k ∧ c i k ≤ (2:Rat)^k

def Grid (p : Nat) (x : Rat) : Prop := x.den ∣ 2^p
def Quantized (B m : Nat) (g : Nat → Row) (q : Seq) : Prop :=
  ∀ i, i < m → ∀ a b, g i = .avg a b → Grid B (q i)

def eye : Mat := fun i j => if i = j then 1 else 0
def mv (m : Nat) (A : Mat) (x : Seq) : Seq := fun i => rs m (fun j => A i j * x j)
def mm (m : Nat) (A B : Mat) : Mat := fun i j => rs m (fun l => A i l * B l j)
def ma (A B : Mat) : Mat := fun i j => A i j + B i j
def Tri (m : Nat) (A : Mat) := ∀ i, i < m → ∀ j, j < m → i ≤ j → A i j = 0

/-- Squaring and doubling share the old power and geometric sum. -/
def dbl (m : Nat) (A : Mat) : Nat → Mat × Mat
  | 0 => (A, eye)
  | d+1 =>
    let (P,S) := dbl m A d
    (mm m P P, ma S (mm m P S))

def mat (g : Nat → Row) (q : Seq) : Mat := fun i j => match g i with
  | .plus | .minus => 0
  | .inv a => -eye a j
  | .avg a b => q i * eye a j + (1-q i) * eye b j

/-- Order n+1 has a right-hand side using only positive orders through n. -/
def rhs (g : Nat → Row) (c : Mat) (n : Nat) : Seq := fun i => match g i with
  | .plus => pos (n+1)
  | .minus => neg (n+1)
  | .inv a => -rs n (fun l => c a (l+1) * c i (n-l))
  | .avg _ _ => 0

end CCV.Series
