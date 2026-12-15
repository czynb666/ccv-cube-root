import CCV.Registers.Columns

namespace CCV.Registers

open CCV.Replay CCV.Generator

variable {d w : Nat} {s : Bank d} {p : List Bool}

private theorem arg_word (w : Nat) (x : Arg d) (s : Bank d) (p : List Bool) :
    word (w+1) (x.val (num p) s) =
      x.bit (fun i => decide (s i % 2 = 1)) (Param.digit p) ::
        word w (x.val (num p.tail) (fun i => s i / 2)) := by
  cases x with
  | zero => simp [Arg.val, Arg.bit, word]
  | reg => rfl
  | param =>
    cases p with
    | nil => simp [Arg.val, Arg.bit, Param.digit, word]
    | cons b p => simp [Arg.val, Arg.bit, Param.digit, num_cons, Nat.add_comm b.toNat,
        Unary.word_cons]

private theorem num_arg (x : Arg d) (hf : Fits w s) (hp : num p < 2^w) :
    num (word w (x.val (num p) s)) = x.val (num p) s := by
  apply num_word
  cases x with
  | zero => exact Nat.two_pow_pos w
  | param => exact hp
  | reg i => exact hf i

private theorem take_word (w n : Nat) : (word w n).take w = word w n :=
  List.take_of_length_le (by simp)

private theorem halve_put (s : Bank d) (j : Fin d) (z : Nat) :
    (fun i => put s j z i / 2) = put (fun i => s i / 2) j (z / 2) := by
  funext i
  by_cases h : i = j <;> simp [put, h]

/-- The next column reads the original bank, even when a source is `j`. -/
private theorem alu_rows (op : Param.Ripple) (j : Fin d) (x y : Arg d) (c : Bool) (z : Nat)
    (h : op.bits c (word w (x.val (num p) s)) (word w (y.val (num p) s)) = word w z) :
    (alu op j x y).rows c (cols w s) p = cols w (put s j z) := by
  induction w generalizing s p c z with
  | zero => rfl
  | succ w ih =>
    rw [arg_word, arg_word, Param.Ripple.bits, word] at h
    obtain ⟨head, tail⟩ := List.cons.inj h
    rw [cols, Sweep.rows, cols, halve_put, List.cons.injEq]
    constructor
    · funext i
      by_cases hi : i = j
      · subst i
        simpa [alu, put, Param.digit] using head
      · simp [alu, put, hi]
    · apply ih
      exact tail

theorem alu_add (j : Fin d) (x y : Arg d) (c : Bool) (hf : Fits w s) (hp : num p < 2^w) :
    (alu Param.adder j x y).rows c (cols w s) p =
      cols w (put s j (x.val (num p) s + y.val (num p) s + c.toNat)) := by
  apply alu_rows
  rw [Param.add_bits, length_word, take_word, num_arg x hf hp, num_arg y hf hp]

theorem alu_sub (j : Fin d) (x y : Arg d) (c : Bool) (hf : Fits w s) (hp : num p < 2^w)
    (h : y.val (num p) s + c.toNat ≤ x.val (num p) s) :
    (alu (Param.subtractor false) j x y).rows c (cols w s) p =
      cols w (put s j (x.val (num p) s - (y.val (num p) s + c.toNat))) := by
  apply alu_rows
  rw [Param.sub_bits, length_word, take_word, num_arg x hf hp, num_arg y hf hp]
  simp only [Bool.false_eq_true, ite_false]
  rw [Nat.add_comm _ (2^w), Nat.add_sub_assoc h, Nat.add_comm (2^w), Unary.word_add_pow]

theorem test_rows (x y : Arg d) (c : Bool) (s : Bank d) (w : Nat) (p : List Bool) :
    (test x y).rows c (cols w s) p = cols w s := by
  induction w generalizing c s p with
  | zero => rfl
  | succ w ih => rw [cols, Sweep.rows, ih]; rfl

private theorem test_ripple (x y : Arg d) (c : Bool) (s : Bank d) (w : Nat) (p : List Bool) :
    (test x y).flag c (cols w s) p =
      (Param.subtractor false).flag c (word w (x.val (num p) s)) (word w (y.val (num p) s)) := by
  induction w generalizing c s p with
  | zero => rfl
  | succ w ih =>
    rw [cols, Sweep.flag, arg_word, arg_word, Param.Ripple.flag]
    exact ih _ _ _

theorem test_flag (x y : Arg d) (c : Bool) (hf : Fits w s) (hp : num p < 2^w) :
    (test x y).flag c (cols w s) p = decide (x.val (num p) s < y.val (num p) s + c.toNat) := by
  rw [test_ripple, Param.sub_flag, length_word, take_word, num_arg x hf hp, num_arg y hf hp]
  rfl

#print axioms alu_add
#print axioms alu_sub
#print axioms test_rows
#print axioms test_flag

end CCV.Registers
