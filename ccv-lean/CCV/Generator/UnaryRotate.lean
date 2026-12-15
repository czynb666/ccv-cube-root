import CCV.Generator.UnaryShift

namespace CCV.Generator.Unary
open CCV.Replay

variable {p r : List Bool} {q : Option Bool}

def rol (k : Nat) : Cmd := copies (left id) k
def ror (k : Nat) : Cmd := copies (right (fun b _ => b)) k

/-- In low-first order the high block moves to the front. -/
theorem exec_rol_append (xs ys : List Bool) :
    Exec p q (xs.length + ys.length) (rol ys.length)
      ⟨r, xs ++ ys, []⟩ ⟨r, ys ++ xs, []⟩ := by
  induction ys generalizing xs with
  | nil => rw [List.append_nil, List.nil_append]; exact .skip (Nat.le_refl _)
  | cons b ys ih =>
    have h := ih (xs ++ [b])
    rw [List.append_assoc, List.singleton_append, ← List.append_assoc ys,
      List.length_append, List.length_singleton] at h
    have step := exec_left (p := p) (r := r) (q := q) id (ys ++ xs) b
    rw [List.length_append] at step
    rw [List.length_cons, List.cons_append]
    exact .seq (h.mono (by omega)) (step.mono (by omega))

private theorem exec_ror_rev (xs ys : List Bool) :
    Exec p q (xs.length + ys.length) (ror xs.length)
      ⟨r, xs.reverse ++ ys, []⟩ ⟨r, ys ++ xs.reverse, []⟩ := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.reverse_nil, List.nil_append, List.append_nil, List.length_nil, Nat.zero_add]
    exact .skip (Nat.le_refl _)
  | cons b xs ih =>
    have h := ih (b :: ys)
    rw [List.length_cons, List.cons_append] at h
    have step := exec_right (p := p) (r := r) (q := q) (fun x _ => x) b (ys ++ xs.reverse)
    rw [List.length_append, List.length_reverse] at step
    rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      ← List.append_assoc ys]
    exact .seq (h.mono (by omega)) (step.mono (by omega))

theorem exec_ror_append (xs ys : List Bool) :
    Exec p q (xs.length + ys.length) (ror xs.length)
      ⟨r, xs ++ ys, []⟩ ⟨r, ys ++ xs, []⟩ := by
  simpa only [List.reverse_reverse, List.length_reverse] using
    (exec_ror_rev (p := p) (r := r) (q := q) xs.reverse ys)

/-- The rotated index, including truncation of both fields. -/
def swap (lo hi i : Nat) := (i / 2^lo) % 2^hi + (i % 2^lo) * 2^hi

theorem swap_lt (lo hi i : Nat) : swap lo hi i < 2^(lo+hi) := by
  have h := Nat.mul_le_mul_right (2^hi) (show i % 2^lo + 1 ≤ 2^lo from
    Nat.mod_lt i (Nat.two_pow_pos lo))
  rw [Nat.succ_mul] at h
  have := Nat.mod_lt (i / 2^lo) (Nat.two_pow_pos hi)
  rw [swap, Nat.pow_add]
  omega

theorem word_swap (lo hi i : Nat) :
    word (lo+hi) (swap lo hi i) = word hi (i / 2^lo) ++ word lo i := by
  rw [Nat.add_comm lo, swap, word_split, word_add_mul_pow, word_mod,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)), Nat.zero_add, word_mod]

theorem exec_rol (lo hi i : Nat) :
    Exec p q (lo+hi) (rol hi) ⟨r, word (lo+hi) i, []⟩ ⟨r, word (lo+hi) (swap lo hi i), []⟩ := by
  rw [word_swap, word_split]
  simpa only [length_word] using (exec_rol_append (p := p) (q := q) (r := r)
    (word lo i) (word hi (i / 2^lo)))

theorem exec_ror (lo hi i : Nat) :
    Exec p q (lo+hi) (ror lo) ⟨r, word (lo+hi) i, []⟩ ⟨r, word (lo+hi) (swap lo hi i), []⟩ := by
  rw [word_swap, word_split]
  simpa only [length_word] using (exec_ror_append (p := p) (q := q) (r := r)
    (word lo i) (word hi (i / 2^lo)))

def signHalf : Cmd := right (fun lo hi => hi.getD lo)
def sar (k : Nat) : Cmd := copies signHalf k

theorem exec_signHalf_bits (xs : List Bool) (b : Bool) :
    Exec p q (xs.length+1) signHalf ⟨r, xs ++ [b], []⟩ ⟨r, (xs ++ [b]).tail ++ [b], []⟩ := by
  cases xs with
  | nil => exact exec_right (fun lo hi => hi.getD lo) b []
  | cons x xs =>
    have h := exec_right (p := p) (r := r) (q := q) (fun lo hi => hi.getD lo) x (xs ++ [b])
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.length_append, List.length_singleton] at h
    exact h

/-- Two's-complement encoding of `i` or `-1-i`. This parametrization makes
    arithmetic right shift (rounding toward minus infinity) uniform in the sign. -/
def signedCode (neg : Bool) (w i : Nat) := if neg then 2^w - 1 - i else i

theorem exec_signHalf (neg : Bool) {w i : Nat} (hi : i < 2^w) :
    Exec p q (w+1) signHalf ⟨r, word (w+1) (signedCode neg (w+1) i), []⟩
      ⟨r, word (w+1) (signedCode neg (w+1) (i/2)), []⟩ := by
  let n := signedCode neg (w+1) i
  have split : n = signedCode neg w i + neg.toNat * 2^w := by
    cases neg <;> simp [n, signedCode, Nat.pow_succ] <;> omega
  have fit : signedCode neg w i < 2^w := by cases neg <;> simp [signedCode] <;> omega
  have half : n/2 < 2^w := by cases neg <;> simp [n, signedCode, Nat.pow_succ] <;> omega
  have out : signedCode neg (w+1) (i/2) = n/2 + neg.toNat * 2^w := by
    cases neg <;> simp [n, signedCode, Nat.pow_succ] <;> omega
  have h := exec_signHalf_bits (p := p) (r := r) (q := q) (word w (signedCode neg w i)) neg
  rw [length_word, ← word_fill_high neg fit, ← split] at h
  have tail : (word (w+1) n).tail = word w (n/2) := by rw [word]; rfl
  rw [tail, ← word_fill_high neg half, ← out] at h
  exact h

theorem exec_sar (k : Nat) (neg : Bool) {w i : Nat} (hi : i < 2^w) :
    Exec p q (w+1) (sar k) ⟨r, word (w+1) (signedCode neg (w+1) i), []⟩
      ⟨r, word (w+1) (signedCode neg (w+1) (i / 2^k)), []⟩ := by
  induction k with
  | zero => rw [Nat.pow_zero, Nat.div_one]; exact .skip (by simp [Store.cost])
  | succ k ih =>
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    exact .seq ih (exec_signHalf neg (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hi))

#print axioms swap_lt
#print axioms exec_rol
#print axioms exec_ror
#print axioms exec_signHalf
#print axioms exec_sar

end CCV.Generator.Unary
