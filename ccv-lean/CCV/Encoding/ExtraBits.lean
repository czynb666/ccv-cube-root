import CCV.Words.Wiring

namespace CCV.Encoding.Extra

open Words

/-- A single flat input: `m` external bits followed by `n` little-endian fields. -/
structure Tape (m k n : Nat) where
  bits : Fin (m + k * n) → Bool

variable {m k n : Nat}

def extend {a : Nat} (x : Fin a → Bool) (i : Nat) : Bool :=
  if h : i < a then x ⟨i, h⟩ else false

def Tape.env (b : Tape m k n) : Nat → Bool := extend b.bits

def Tape.input (b : Tape m k n) (i : Nat) : Bool :=
  if i < m then b.env i else false

def fieldWord (m k i : Nat) : Word := fun j => .var (m + k * i + j)

def Tape.field (b : Tape m k n) (i : Nat) : Nat := val b.env k (fieldWord m k i)

theorem field_bound {i j : Nat} (hi : i < n) (hj : j < k) :
    m + k * i + j < m + k * n := by
  have h := Nat.mul_le_mul_left k hi
  rw [Nat.mul_succ] at h
  omega

def digit (a : Nat) : Nat → Bool
  | 0 => decide (a % 2 = 1)
  | j + 1 => digit (a / 2) j

def binary (a : Nat) : Word := fun j => .lit (digit a j)

theorem val_binary (ρ : Nat → Bool) {a : Nat} (h : a < 2 ^ k) : val ρ k (binary a) = a := by
  induction k generalizing a with
  | zero => simp [val] at *; omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rw [Nat.add_comm k 1, Wire.split_val, Nat.pow_one]
    have shift : (fun i => binary a (1 + i)) = binary (a / 2) := by
      funext i
      rw [Nat.add_comm]
      rfl
    rw [shift, ih (by omega)]
    by_cases e : a % 2 = 1 <;> simp [val, binary, digit, Expr.eval, e] <;> omega

theorem val_congr {x y : Word} {ρ σ : Nat → Bool}
    (h : ∀ j, j < k → (x j).eval ρ = (y j).eval σ) : val ρ k x = val σ k y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [val, val, h k (Nat.lt_succ_self _), ih (fun i hi => h i (by omega))]

def pack (k n : Nat) (x : Fin m → Bool) (f : Nat → Nat) : Tape m k n where
  bits p := if h : p.val < m then x ⟨p.val, h⟩ else
    digit (f ((p.val - m) / k)) ((p.val - m) % k)

@[simp] theorem input_pack (k n : Nat) (x : Fin m → Bool) (f : Nat → Nat) :
    (pack k n x f).input = extend x := by
  funext i
  by_cases hi : i < m
  · have hp : i < m + k * n := by omega
    simp [Tape.input, Tape.env, extend, hi, hp, pack]
  · simp [Tape.input, hi, extend]

theorem field_pack (x : Fin m → Bool) (f : Nat → Nat) {i : Nat}
    (hi : i < n) (h : f i < 2 ^ k) : (pack k n x f).field i = f i := by
  refine Eq.trans (val_congr (y := binary (f i)) (σ := fun _ => false) ?_) (val_binary _ h)
  intro j hj
  have hp := field_bound (m := m) hi hj
  have hz : ¬ m + k * i + j < m := by omega
  simp only [fieldWord, Expr.eval, Tape.env, extend, hp, dite_true, pack, hz, dite_false,
    binary, show m + k * i + j - m = j + k * i by omega]
  rw [Nat.add_mul_div_left _ _ (by omega : 0 < k), Nat.div_eq_of_lt hj, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

/-- A fixed width determined by a bound, not by the actual input. -/
def width (b : Nat) : Nat := b.log2 + 1

theorem fits {a b : Nat} (h : a ≤ b) : a < 2 ^ width b := Nat.lt_of_le_of_lt h Nat.lt_log2_self

#print axioms val_binary
#print axioms field_pack
#print axioms input_pack

end CCV.Encoding.Extra
