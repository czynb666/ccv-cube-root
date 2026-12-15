import CCV.Generator.UnaryBits

namespace CCV.Generator.Param
open CCV.Replay

/-- A serial transducer with one bit of state. Its inputs, in order, are the
    state, the exposed work bit, and the parameter bit (zero beyond EOF). -/
structure Ripple where
  emit : Bool → Bool → Bool → Bool
  next : Bool → Bool → Bool → Bool

def digit (p : List Bool) : Bool := p.head?.getD false

namespace Ripple

def bits (r : Ripple) : Bool → List Bool → List Bool → List Bool
  | _, [], _ => []
  | c, x :: a, p => r.emit c x (digit p) :: r.bits (r.next c x (digit p)) a p.tail

def flag (r : Ripple) : Bool → List Bool → List Bool → Bool
  | c, [], _ => c
  | c, x :: a, p => r.flag (r.next c x (digit p)) a p.tail

@[simp] theorem length_bits (r : Ripple) (c : Bool) (a p : List Bool) :
    (r.bits c a p).length = a.length := by
  induction a generalizing c p with
  | nil => rfl
  | cons _ _ ih => simp only [bits, List.length_cons, ih]

def preserve (r : Ripple) : Ripple := { r with emit := fun _ x _ => x }

@[simp] theorem bits_preserve (r : Ripple) (c : Bool) (a p : List Bool) :
    r.preserve.bits c a p = a := by
  induction a generalizing c p with
  | nil => rfl
  | cons _ _ ih => rw [bits, ih]; rfl

@[simp] theorem flag_preserve (r : Ripple) (c : Bool) (a p : List Bool) :
    r.preserve.flag c a p = r.flag c a p := by
  induction a generalizing c p with
  | nil => rfl
  | cons _ _ ih => rw [flag, ih]; rfl

end Ripple

theorem num_lt (a : List Bool) : num a < 2 ^ a.length := by
  have h := Nat.mod_lt (num a) (Nat.two_pow_pos a.length)
  rwa [← Unary.num_word_mod, Unary.word_num] at h

theorem split_num (w : Nat) (p : List Bool) :
    num p = num (p.take w) + 2 ^ w * num (p.drop w) := by
  induction w generalizing p with
  | zero => simp
  | succ w ih =>
    cases p with
    | nil => simp
    | cons x p =>
      simp only [List.take_succ_cons, List.drop_succ_cons, num_cons, Nat.pow_succ,
        Nat.mul_comm (2 ^ w) 2, Nat.mul_assoc 2]
      have := ih p
      omega

theorem num_take (w : Nat) (p : List Bool) : num (p.take w) = num p % 2 ^ w := by
  have h := Nat.lt_of_lt_of_le (num_lt (p.take w))
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by rw [List.length_take]; exact Nat.min_le_left _ _ : (p.take w).length ≤ w))
  rw [split_num w p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

theorem num_take_succ (w : Nat) (p : List Bool) :
    num (p.take (w+1)) = (digit p).toNat + 2 * num (p.tail.take w) := by
  cases p with
  | nil => simp [digit]
  | cons => rfl

private def maj (x y c : Bool) : Bool := (x && y) || (x && c) || (y && c)

def adder : Ripple := ⟨fun c x y => x ^^ y ^^ c, fun c x y => maj x y c⟩

/-- Reversing the operands computes parameter minus address. -/
def subtractor (rev : Bool) : Ripple :=
  ⟨fun c x y => x ^^ y ^^ c, fun c x y => if rev then maj (!y) x c else maj (!x) y c⟩

private theorem add_digit (c x y : Bool) :
    (adder.emit c x y).toNat + 2 * (adder.next c x y).toNat =
      x.toNat + y.toNat + c.toNat := by
  cases c <;> cases x <;> cases y <;> rfl

private theorem sub_digit (rev c x y : Bool) :
    (if rev then y.toNat else x.toNat) + 2 * ((subtractor rev).next c x y).toNat =
      ((subtractor rev).emit c x y).toNat + (if rev then x.toNat else y.toNat) + c.toNat := by
  cases rev <;> cases c <;> cases x <;> cases y <;> rfl

theorem add_balance (c : Bool) (a p : List Bool) :
    num (adder.bits c a p) + 2 ^ a.length * (adder.flag c a p).toNat =
      num a + num (p.take a.length) + c.toNat := by
  induction a generalizing c p with
  | nil => simp [Ripple.bits, Ripple.flag]
  | cons x a ih =>
    rw [Ripple.bits, Ripple.flag, List.length_cons, num_cons, num_cons, num_take_succ,
      Nat.pow_succ, Nat.mul_comm (2 ^ a.length) 2, Nat.mul_assoc 2]
    have hd := add_digit c x (digit p)
    have ht := ih (adder.next c x (digit p)) p.tail
    omega

theorem sub_balance (rev c : Bool) (a p : List Bool) :
    (if rev then num (p.take a.length) else num a) +
        2 ^ a.length * ((subtractor rev).flag c a p).toNat =
      num ((subtractor rev).bits c a p) +
        (if rev then num a else num (p.take a.length)) + c.toNat := by
  induction a generalizing c p with
  | nil => simp [Ripple.bits, Ripple.flag]
  | cons x a ih =>
    rw [Ripple.bits, Ripple.flag, List.length_cons, num_cons, num_cons, num_take_succ,
      Nat.pow_succ, Nat.mul_comm (2 ^ a.length) 2, Nat.mul_assoc 2]
    have hd := sub_digit rev c x (digit p)
    have ht := ih ((subtractor rev).next c x (digit p)) p.tail
    cases rev <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hd ht ⊢ <;> omega

theorem add_flag (c : Bool) (a p : List Bool) :
    adder.flag c a p = decide (2 ^ a.length ≤ num a + num (p.take a.length) + c.toNat) := by
  have h := add_balance c a p
  have lt := num_lt (adder.bits c a p)
  rw [Ripple.length_bits] at lt
  cases e : adder.flag c a p <;> simp [e] at h ⊢ <;> omega

theorem sub_flag (rev c : Bool) (a p : List Bool) :
    (subtractor rev).flag c a p = decide ((if rev then num (p.take a.length) else num a) <
      (if rev then num a else num (p.take a.length)) + c.toNat) := by
  have h := sub_balance rev c a p
  have lt := num_lt ((subtractor rev).bits c a p)
  rw [Ripple.length_bits] at lt
  cases e : (subtractor rev).flag c a p <;> simp [e] at h ⊢ <;> omega

theorem add_bits (c : Bool) (a p : List Bool) :
    adder.bits c a p = word a.length (num a + num (p.take a.length) + c.toNat) := by
  rw [← add_balance, Nat.mul_comm, Unary.word_add_mul_pow]
  simpa only [Ripple.length_bits] using (Unary.word_num (adder.bits c a p)).symm

theorem sub_bits (rev c : Bool) (a p : List Bool) :
    (subtractor rev).bits c a p = word a.length
      ((if rev then num (p.take a.length) else num a) + 2 ^ a.length -
        ((if rev then num a else num (p.take a.length)) + c.toNat)) := by
  have h := sub_balance rev c a p
  have hp := Nat.two_pow_pos a.length
  let z := (subtractor rev).bits c a p
  have hz : word a.length (num z) = z := by
    simpa only [z, Ripple.length_bits] using Unary.word_num z
  cases e : (subtractor rev).flag c a p <;> simp only [e, Bool.toNat_true, Bool.toNat_false,
    Nat.mul_zero, Nat.mul_one] at h
  · rw [← Unary.word_add_pow a.length (num z)] at hz
    exact (congrArg (word a.length) (by unfold z; omega)).trans hz |>.symm
  · exact (congrArg (word a.length) (by unfold z; omega)).trans hz |>.symm

#print axioms add_balance
#print axioms sub_balance
#print axioms add_flag
#print axioms sub_flag
#print axioms add_bits
#print axioms sub_bits

end CCV.Generator.Param
