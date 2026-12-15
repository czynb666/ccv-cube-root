import CCV.Replay.Word

namespace CCV.Generator.Unary
open CCV.Replay

/-- The width convention truncates, even when a caller supplies a large index. -/
theorem word_add_pow (w i : Nat) : word w (i + 2^w) = word w i := by
  induction w generalizing i with
  | zero => rfl
  | succ w ih =>
    rw [Nat.pow_succ, word, Nat.add_mul_mod_self_right,
      Nat.add_mul_div_right _ _ (by decide : 0 < 2), ih]
    rfl

theorem word_add_mul_pow (w i k : Nat) : word w (i + k * 2^w) = word w i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, word_add_pow, ih]

theorem word_mod (w i : Nat) : word w (i % 2^w) = word w i := by
  have h := word_add_mul_pow w (i % 2^w) (i / 2^w)
  rw [Nat.mul_comm, Nat.mod_add_div] at h
  exact h.symm

theorem num_word_mod (w i : Nat) : num (word w i) = i % 2^w := by
  rw [← word_mod, num_word (Nat.mod_lt _ (Nat.two_pow_pos _))]

theorem word_cons (b : Bool) (w i : Nat) :
    word (w+1) (2*i + b.toNat) = b :: word w i := by
  rw [word, show (2*i + b.toNat) / 2 = i by cases b <;> simp <;> omega]
  cases b <;> simp <;> omega

theorem word_num (xs : List Bool) : word xs.length (num xs) = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => rw [List.length_cons, num_cons, Nat.add_comm b.toNat, word_cons, ih]

theorem word_split (lo hi i : Nat) :
    word (lo + hi) i = word lo i ++ word hi (i / 2^lo) := by
  induction lo generalizing i with
  | zero => simp [word]
  | succ lo ih =>
    simp only [Nat.succ_add, word, ih, List.cons_append, Nat.div_div_eq_div_mul, Nat.pow_succ]
    rw [Nat.mul_comm 2]

theorem word_snoc (w i : Nat) :
    word (w+1) i = word w i ++ [decide (i / 2^w % 2 = 1)] := by
  rw [word_split]; rfl

theorem word_fill_high (b : Bool) {w i : Nat} (hi : i < 2^w) :
    word (w+1) (i + b.toNat * 2^w) = word w i ++ [b] := by
  rw [word_snoc, word_add_mul_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hi, Nat.zero_add]
  cases b <;> rfl

/-- Pure output specification. Propagate through ones for carry or zeros for borrow. -/
def ripple (c : Bool) : List Bool → List Bool
  | [] => []
  | b :: xs => if b = c then (!c) :: ripple c xs else c :: xs

@[simp] theorem length_ripple (c : Bool) (xs : List Bool) :
    (ripple c xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [ripple, ih, apply_ite List.length]

theorem ripple_cancel (c : Bool) (xs : List Bool) : ripple (!c) (ripple c xs) = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases c <;> cases b <;> simp_all [ripple]

theorem ripple_inc (w i : Nat) : ripple true (word w i) = word w (i+1) := by
  induction w generalizing i with
  | zero => rfl
  | succ w ih =>
    simp only [word]
    by_cases h : i % 2 = 1
    · simp [ripple, h, show (i+1) % 2 = 0 by omega, show (i+1) / 2 = i/2+1 by omega, ih]
    · simp [ripple, h, show (i+1) % 2 = 1 by omega, show (i+1) / 2 = i/2 by omega]

theorem ripple_dec (w i : Nat) : ripple false (word w (i+1)) = word w i := by
  rw [← ripple_inc]
  exact ripple_cancel true _

end CCV.Generator.Unary
