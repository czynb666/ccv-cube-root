import CCV.Replay.Word

namespace CCV.Generator.Count
open CCV.Replay

/-- A block of identical low bits over an untouched high part. -/
def block (b : Bool) (k : Nat) (xs : List Bool) := List.replicate k b ++ xs

@[simp] theorem block_zero (b : Bool) (xs : List Bool) : block b 0 xs = xs := rfl

theorem block_cons (b : Bool) (k : Nat) (xs : List Bool) :
    block b (k + 1) xs = b :: block b k xs := by
  simp only [block, List.replicate_succ, List.cons_append]

theorem block_last (b : Bool) (k : Nat) (xs : List Bool) :
    block b (k + 1) xs = block b k (b :: xs) := by
  induction k with
  | zero => rw [block_cons, block_zero, block_zero]
  | succ k ih => rw [block_cons, ih, block_cons]

@[simp] theorem block_length (b : Bool) (k : Nat) (xs : List Bool) :
    (block b k xs).length = k + xs.length := by simp [block]

theorem word_zero (w : Nat) : word w 0 = block false w [] := by
  induction w with
  | zero => rfl
  | succ w ih => rw [word, block_cons, Nat.zero_div, ih]; rfl

theorem word_max (w : Nat) : word w (2 ^ w - 1) = block true w [] := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have hp : 0 < 2 ^ w := Nat.pow_pos (by decide)
    rw [word, block_cons, Nat.pow_succ,
      show (2 ^ w * 2 - 1) % 2 = 1 by omega,
      show (2 ^ w * 2 - 1) / 2 = 2 ^ w - 1 by omega, ih]
    rfl

/-- The two consecutive words have a common high part. The intervening
    one is exactly where a scan across low zeroes must stop. -/
theorem borrow_shape {w i : Nat} (hi : i + 1 < 2 ^ w) :
    ∃ k xs, word w (i + 1) = block false k (true :: xs) ∧
      word w i = block true k (false :: xs) := by
  induction w generalizing i with
  | zero => simp at hi
  | succ w ih =>
    rw [Nat.pow_succ] at hi
    by_cases ho : i % 2 = 1
    · obtain ⟨k, xs, h₁, h₂⟩ := ih (i := i / 2) (by omega)
      refine ⟨k + 1, xs, ?_, ?_⟩
      · rw [word, block_cons, show (i + 1) % 2 = 0 by omega,
          show (i + 1) / 2 = i / 2 + 1 by omega, h₁]
        rfl
      · rw [word, block_cons, ho, h₂]; rfl
    · refine ⟨0, word w (i / 2), ?_, ?_⟩
      · rw [word, show (i + 1) % 2 = 1 by omega, show (i + 1) / 2 = i / 2 by omega]
        rfl
      · rw [word, show i % 2 = 0 by omega]; rfl

/-- No canonicality condition is imposed on a binary parameter tape. -/
theorem word_repr (xs : List Bool) :
    num xs < 2 ^ xs.length ∧ word xs.length (num xs) = xs := by
  induction xs with
  | nil => exact ⟨by decide, rfl⟩
  | cons b xs ih =>
    rw [List.length_cons, Nat.pow_succ, num_cons, word]
    have hd : (b.toNat + 2 * num xs) / 2 = num xs := by cases b <;> simp <;> omega
    have hm : (b.toNat + 2 * num xs) % 2 = b.toNat := by cases b <;> simp <;> omega
    rw [hd, hm, ih.2]
    cases b <;> simp <;> omega

#print axioms borrow_shape
#print axioms word_max
#print axioms word_repr

end CCV.Generator.Count
