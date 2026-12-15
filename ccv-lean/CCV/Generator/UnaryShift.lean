import CCV.Generator.UnaryCore

namespace CCV.Generator.Unary
open CCV.Replay

variable {p r : List Bool} {q : Option Bool}

private def leftEnd (b : Bool) : Cmd :=
  .seq (.act fun _ => ⟨.stay, .keep, .pop⟩)
    (.seq restore (.act fun _ => ⟨.stay, .push b, .keep⟩))

/-- The old MSB selects the low fill bit in finite control. Drop before pushing. -/
def left (f : Bool → Bool) : Cmd :=
  .seq (collect id) (.branch (fun v => v.aux.isSome)
    (.branch (fun v => v.aux.getD false) (leftEnd (f true)) (leftEnd (f false))) .skip)

private def rightEnd (f : Option Bool → Bool) : Cmd :=
  .seq (.act fun _ => ⟨.stay, .pop, .keep⟩) (.seq (collect id)
    (.seq (.act fun v => ⟨.stay, .push (f v.aux), .keep⟩) restore))

/-- Save the low bit by branching. After reversal the auxiliary top gives
    the old sign bit, except at width one, when it was the saved low bit. -/
def right (f : Bool → Option Bool → Bool) : Cmd :=
  .branch (fun v => v.main.isSome)
    (.branch (fun v => v.main.getD false) (rightEnd (f true)) (rightEnd (f false))) .skip

theorem exec_left_nil (f : Bool → Bool) :
    Exec p q 0 (left f) ⟨r, [], []⟩ ⟨r, [], []⟩ :=
  .seq (.stop rfl (Nat.le_refl 0)) (.no rfl (.skip (Nat.le_refl 0)))

theorem exec_right_nil (f : Bool → Option Bool → Bool) :
    Exec p q 0 (right f) ⟨r, [], []⟩ ⟨r, [], []⟩ := .no rfl (.skip (Nat.le_refl 0))

theorem exec_left (f : Bool → Bool) (xs : List Bool) (b : Bool) :
    Exec p q (xs.length+1) (left f) ⟨r, xs ++ [b], []⟩ ⟨r, f b :: xs, []⟩ := by
  have rev := exec_reverse (p := p) (r := r) (q := q) (S := xs.length+1) (xs ++ [b]) (by simp)
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at rev
  have back := exec_restore_reverse (p := p) (q := q) (r := r) (S := xs.length+1) [] xs (by simp)
  rw [List.append_nil] at back
  have finish : Exec p q (xs.length+1) (leftEnd (f b))
      ⟨r, [], b :: xs.reverse⟩ ⟨r, f b :: xs, []⟩ :=
    .seq (.act rev.end_le back.start_le) (.seq back (.act back.end_le (Nat.le_refl _)))
  refine .seq rev (.yes rfl ?_)
  cases b with
  | false => exact .no rfl finish
  | true => exact .yes rfl finish

theorem exec_right (f : Bool → Option Bool → Bool) (b : Bool) (xs : List Bool) :
    Exec p q (xs.length+1) (right f) ⟨r, b :: xs, []⟩ ⟨r, xs ++ [f b xs.reverse.head?], []⟩ := by
  have rev := exec_reverse (p := p) (r := r) (q := q) xs (Nat.le_succ _)
  have back := exec_restore_reverse (p := p) (q := q) (r := r) (S := xs.length+1)
    [f b xs.reverse.head?] xs (by simp [Nat.add_comm])
  have finish : Exec p q (xs.length+1) (rightEnd (f b))
      ⟨r, b :: xs, []⟩ ⟨r, xs ++ [f b xs.reverse.head?], []⟩ :=
    .seq (.act (Nat.le_refl _) rev.start_le) (.seq rev (.seq (.act rev.end_le back.start_le) back))
  refine .yes rfl ?_
  cases b with
  | false => exact .no rfl finish
  | true => exact .yes rfl finish

def doubleBit (b : Bool) : Cmd := left (fun _ => b)
def double : Cmd := doubleBit false
def halve : Cmd := right (fun _ _ => false)

theorem exec_doubleBit (b : Bool) (w i : Nat) :
    Exec p q w (doubleBit b) ⟨r, word w i, []⟩ ⟨r, word w (2*i+b.toNat), []⟩ := by
  cases w with
  | zero => exact exec_left_nil _
  | succ w =>
    rw [word_snoc, word_cons]
    simpa only [doubleBit, length_word] using (exec_left (p := p) (q := q) (r := r)
      (fun _ => b) (word w i) (decide (i / 2^w % 2 = 1)))

theorem exec_double (w i : Nat) :
    Exec p q w double ⟨r, word w i, []⟩ ⟨r, word w (2*i), []⟩ := exec_doubleBit false w i

theorem exec_halve {w i : Nat} (hi : i < 2^w) :
    Exec p q w halve ⟨r, word w i, []⟩ ⟨r, word w (i/2), []⟩ := by
  cases w with
  | zero => exact exec_right_nil _
  | succ w =>
    rw [Nat.pow_succ] at hi
    have high := word_fill_high false (w := w) (i := i/2) (by omega)
    simp only [Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at high
    rw [high, word]
    simpa only [halve, length_word] using (exec_right (p := p) (q := q) (r := r)
      (fun _ _ => false) (decide (i % 2 = 1)) (word w (i/2)))

def shl (k : Nat) : Cmd := copies double k
def shr (k : Nat) : Cmd := copies halve k

theorem exec_shl (w i k : Nat) :
    Exec p q w (shl k) ⟨r, word w i, []⟩ ⟨r, word w (2^k*i), []⟩ := by
  induction k with
  | zero => rw [Nat.pow_zero, Nat.one_mul]; exact .skip (by simp [Store.cost])
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^k), Nat.mul_assoc]
    exact .seq ih (exec_double _ _)

theorem exec_shr (k : Nat) {w i : Nat} (hi : i < 2^w) :
    Exec p q w (shr k) ⟨r, word w i, []⟩ ⟨r, word w (i / 2^k), []⟩ := by
  induction k with
  | zero => rw [Nat.pow_zero, Nat.div_one]; exact .skip (by simp [Store.cost])
  | succ k ih =>
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    exact .seq ih (exec_halve (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hi))

theorem exec_shr_wrap (w i k : Nat) :
    Exec p q w (shr k) ⟨r, word w i, []⟩ ⟨r, word w (i % 2^w / 2^k), []⟩ := by
  have h := exec_shr (p := p) (q := q) (r := r) k (Nat.mod_lt i (Nat.two_pow_pos w))
  rwa [word_mod] at h

/-- Append a fixed binary path to an index, highest branch first. The list is
    static program syntax in low-bit-first order, not a work tape. -/
def appendLow : List Bool → Cmd
  | [] => .skip
  | b :: bs => .seq (appendLow bs) (doubleBit b)

theorem exec_appendLow (bs : List Bool) (w i : Nat) :
    Exec p q w (appendLow bs) ⟨r, word w i, []⟩ ⟨r, word w (2^bs.length*i + num bs), []⟩ := by
  induction bs with
  | nil =>
    simp only [List.length_nil, Nat.pow_zero, Nat.one_mul, num_nil, Nat.add_zero]
    exact .skip (by simp [Store.cost])
  | cons b bs ih =>
    rw [List.length_cons, num_cons, Nat.pow_succ, Nat.mul_comm (2^bs.length), Nat.mul_assoc,
      show 2*(2^bs.length*i) + (b.toNat + 2*num bs) = 2*(2^bs.length*i + num bs) + b.toNat by omega]
    exact .seq ih (exec_doubleBit b _ _)

theorem exec_appendLow_word (w i k j : Nat) :
    Exec p q w (appendLow (word k j)) ⟨r, word w i, []⟩
      ⟨r, word w (2^k*i + j % 2^k), []⟩ := by
  simpa only [length_word, num_word_mod] using
    (exec_appendLow (p := p) (q := q) (r := r) (word k j) w i)

#print axioms exec_left
#print axioms exec_right
#print axioms exec_doubleBit
#print axioms exec_double
#print axioms exec_halve
#print axioms exec_shl
#print axioms exec_shr
#print axioms exec_shr_wrap
#print axioms exec_appendLow_word

end CCV.Generator.Unary
