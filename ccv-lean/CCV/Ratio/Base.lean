import Init

namespace CCV.Ratio

abbrev Seq := Nat → Rat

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

def unit : Seq := fun k => if k = 0 then 1 else 0
def pos : Seq := fun k => if k = 0 ∨ k = 1 then 1 else 0
def neg : Seq := fun k => (-1 : Rat)^k
def mix (q x y : Rat) := q*x + (1-q)*y
def blend (q : Rat) (c d : Seq) : Seq := fun i => mix q (c i) (d i)
def conv (c d : Seq) (k : Nat) := rs (k+1) (fun i => c i * d (k-i))
def scaled (c : Seq) : Seq := fun k => (1/2 : Rat)^k * c k
def poly (B : Nat) (c : Seq) := rs (B+1) (fun k => (1/8 : Rat)^k * c k)

def Recip (B : Nat) (c d : Seq) : Prop := d 0 = 1 ∧ ∀ n, n < B →
  d (n+1) = -c (n+1) - rs n (fun i => c (i+1) * d (n-i))

-- Ordinary coordinates are observed only on [0,B]. The last slot is separate.
structure Vec where
  xs : Seq
  star : Rat

def Same (B : Nat) (x y : Vec) := (∀ k, k ≤ B → x.xs k = y.xs k) ∧ x.star = y.star

def proj (B : Nat) (x : Vec) :=
  rs (B+1) (fun k => (1/4 : Rat)^k * x.xs k) + (1/4 : Rat)^B * x.star

def T (B : Nat) (c : Seq) (s : Rat) (x : Vec) : Vec :=
  let y := conv (scaled c) x.xs
  ⟨y, (4 : Rat)^B * (s * proj B x - rs (B+1) (fun k => (1/4 : Rat)^k * y k))⟩

def shift (B : Nat) (x : Vec) : Vec :=
  ⟨fun k => if k = 0 then 0 else x.xs (k-1)/2, (x.xs B + x.star)/8⟩
def addV (x y : Vec) : Vec := ⟨fun k => x.xs k + y.xs k, x.star + y.star⟩
def mixV (q : Rat) (x y : Vec) : Vec := ⟨blend q x.xs y.xs, mix q x.star y.star⟩
def e0 : Vec := ⟨unit, 0⟩
def N (B : Nat) (x : Vec) := rs (B+1) (fun i => x.xs i * x.xs i) + x.star * x.star
def subV (x y : Vec) : Vec := ⟨fun i => x.xs i - y.xs i, x.star - y.star⟩
def F (B : Nat) (x y : Vec) :=
  (rs (B+1) (fun i => x.xs i * y.xs i) + x.star * y.star) - 2 * N B (subV y x)

end CCV.Ratio
