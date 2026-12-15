import CCV.Generator.Register

namespace CCV.Generator.Register

open CCV.Replay
variable {p : List Bool} {q : Option Bool} {k w i : Nat}

def times (k : Nat) : Cmd :=
  .seq (seed k) (.seq (Count.down (add k false).swap) Transfer.move.swap)

private theorem times_loop (hw : w = k*p.length) (hi : i < 2^w) (z : Nat) :
    Exec p q (2*w+1) (Count.down (add k false).swap) ⟨p, word w i, word w z⟩
      ⟨p, [], word w (z+i*num p)⟩ := by
  induction i generalizing z with
  | zero => rw [Nat.zero_mul, Nat.add_zero]; exact Count.down_zero (by simp; omega)
  | succ i ih =>
    have step := add_exec (a := word w i) (q := q) (r := p) (S := 2*w+1) false z hw
      (by simp; omega)
    rw [Nat.succ_mul i (num p), show z+(i*num p+num p) = z+num p+i*num p by omega]
    exact Count.down_succ hi (by simp; omega) step.swap (ih (by omega) (z+num p))

/-- Multiply the run-time address by the run-time parameter. The parameter
    is read afresh for each addition. The `k` in the code is a fixed ratio. -/
theorem times_exec (hw : w = k*p.length) (hi : i < 2^w) :
    Exec p q (2*w+1) (times k) ⟨p, word w i, []⟩ ⟨p, word w (i * num p), []⟩ := by
  have h := times_loop (q := q) hw hi 0
  rw [Nat.zero_add] at h
  exact .seq (seed_exec _ hw (by simp; omega)) (.seq h (Transfer.unload_exec _ (by simp)))

private def eof : Cmd :=
  .loop (fun v => v.param.isSome) (.act fun _ => ⟨.next, .keep, .keep⟩)

private theorem eof_exec (r a b : List Bool) {S : Nat} (hs : a.length + b.length ≤ S) :
    Exec p q S eof ⟨r, a, b⟩ ⟨[], a, b⟩ := by
  induction r with
  | nil => exact .stop rfl hs
  | cons _ _ ih => exact .more rfl (.act hs hs) ih

private def advance (k : Nat) : Cmd := .seq eof (add k true).swap

private theorem advance_exec (hw : w = k*p.length) (i z : Nat) :
    Exec p q (2*w+1) (advance k) ⟨p, word w i, word w z⟩ ⟨p, word w i, word w (z+1)⟩ := by
  have h := (add_exec (r := []) (a := word w i) (q := q) (S := 2*w+1) true z hw
    (by simp; omega)).swap
  exact .seq (eof_exec _ _ _ (by simp; omega)) h

private def subStep (k : Nat) : Cmd := applyReg k (Param.subtractor false) false
  (fun borrow => if borrow then eof else advance k)

private def reduce (k : Nat) : Cmd := .loop (fun v => v.param.isSome) (subStep k)

private theorem sub_exec (hw : w = k*p.length) (hi : i < 2^w) (hp : num p < 2^w)
    (z : Nat) :
    Exec p q (2*w+1) (subStep k) ⟨p, word w i, word w z⟩
      (if i < num p then ⟨[], word w (i + 2^w - num p), word w z⟩
        else ⟨p, word w (i-num p), word w (z+1)⟩) := by
  refine apply_exec _ _ _ _ (by simpa) (by simp; omega) ?_
  rw [Param.sub_flag, Param.subtractor_word, length_word, num_word hi, Param.num_take,
    Nat.mod_eq_of_lt hp]
  simp only [Bool.false_eq_true, ite_false, Bool.toNat_false, Nat.add_zero, Nat.mod_eq_of_lt hp]
  by_cases h : i < num p
  · rw [decide_eq_true h, ite_eq_left h]
    exact eof_exec _ _ _ (by simp; omega)
  · rw [decide_eq_false h, ite_eq_right h, show i + 2^w - num p = (i-num p) + 2^w by omega,
      Unary.word_add_pow]
    exact advance_exec hw _ _

private theorem reduce_exec (hw : w = k*p.length) (hi : i < 2^w)
    (hp : num p < 2^w) (hn : 0 < num p) (z : Nat) :
    ∃ y, Exec p q (2*w+1) (reduce k) ⟨p, word w i, word w z⟩
      ⟨[], word w y, word w (z + i / num p)⟩ := by
  have head : p.head?.isSome = true := by cases p <;> simp_all
  induction i using Nat.strongRecOn generalizing z with
  | ind i ih =>
    have step := sub_exec (q := q) hw hi hp z
    by_cases h : i < num p
    · rw [ite_eq_left h] at step
      rw [Nat.div_eq_of_lt h, Nat.add_zero]
      exact ⟨_, .more head step (.stop rfl step.end_le)⟩
    rw [ite_eq_right h] at step
    obtain ⟨y, tail⟩ := ih (i-num p) (by omega) (by omega) (z+1)
    have hd : i / num p = (i-num p) / num p + 1 := by
      have eq := Nat.add_div_right (i-num p) hn
      rwa [Nat.sub_add_cancel (by omega : num p ≤ i)] at eq
    rw [hd, show z + ((i-num p)/num p + 1) = z+1 + (i-num p)/num p by omega]
    exact ⟨y, .more head step tail⟩

private def erase : Cmd := .loop (fun v => v.main.isSome) (.act fun _ => ⟨.stay, .pop, .keep⟩)

private theorem erase_exec (a b : List Bool) {S : Nat} (hs : a.length+b.length ≤ S) :
    Exec p q S erase ⟨[], a, b⟩ ⟨[], [], b⟩ := by
  induction a with
  | nil => exact .stop rfl hs
  | cons _ _ ih =>
    have tail := ih (by simp at hs; omega)
    exact .more rfl (.act hs tail.start_le) tail

def quotient (k : Nat) : Cmd :=
  .seq (seed k) (.seq (reduce k) (.seq erase (.seq Transfer.move.swap Count.rewind)))

/-- Repeated subtraction increments a separate quotient register. The
    underflowed remainder is discarded. The divisor must be positive and fit. -/
theorem quotient_exec (hw : w = k*p.length) (hi : i < 2^w) (hp : num p < 2^w)
    (hn : 0 < num p) :
    Exec p q (2*w+1) (quotient k) ⟨p, word w i, []⟩ ⟨p, word w (i/num p), []⟩ := by
  obtain ⟨y, h⟩ := reduce_exec (q := q) hw hi hp hn 0
  rw [Nat.zero_add] at h
  exact .seq (seed_exec _ hw (by simp; omega)) (.seq h (.seq (erase_exec _ _ h.end_le)
    (.seq (Transfer.unload_exec _ (by simp)) (Count.rewind_exec (by simp; omega)))))

#print axioms times_exec
#print axioms quotient_exec

end CCV.Generator.Register
