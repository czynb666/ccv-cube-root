import CCV.Generator.ParamLoop

namespace CCV.Generator.Param
open CCV.Replay

variable {p d : List Bool} {q : Option Bool}

private theorem low_add (w x y : Nat) :
    word w (x % 2^w + y) = word w (x + y) := by
  have h := Unary.word_add_mul_pow w (x % 2^w + y) (x / 2^w)
  rw [Nat.add_right_comm, Nat.mul_comm (x / 2^w), Nat.mod_add_div] at h
  exact h.symm

theorem adder_word (w i : Nat) (c : Bool) (d : List Bool) :
    adder.bits c (word w i) d = word w (i + num d + c.toNat) := by
  rw [add_bits, length_word, Unary.num_word_mod, num_take, Nat.add_assoc, low_add,
    Nat.add_comm i, Nat.add_assoc, low_add]
  congr 1; omega

private theorem low_sub (w x y : Nat) (c : Bool) :
    word w (x % 2^w + 2^w - (y % 2^w + c.toNat)) =
      word w (x + 2^w - (y % 2^w + c.toNat)) := by
  have h : y % 2^w + c.toNat ≤ 2^w := by
    have := Nat.mod_lt y (Nat.two_pow_pos w)
    cases c <;> simp <;> omega
  rw [Nat.add_sub_assoc h, low_add, Nat.add_sub_assoc h]

theorem subtractor_word (w i : Nat) (rev c : Bool) (d : List Bool) :
    (subtractor rev).bits c (word w i) d = word w
      ((if rev then num d else i) + 2^w - ((if rev then i else num d) % 2^w + c.toNat)) := by
  rw [sub_bits, length_word, Unary.num_word_mod, num_take]
  cases rev <;> exact low_sub _ _ _ _

private theorem exact_sub (w x y : Nat) (c : Bool) (h : y + c.toNat ≤ x) :
    word w (x + 2^w - (y % 2^w + c.toNat)) = word w (x - (y + c.toNat)) := by
  have e : x + 2^w - (y % 2^w + c.toNat) = x - (y + c.toNat) + (y / 2^w + 1) * 2^w := by
    rw [Nat.succ_mul, Nat.mul_comm (y / 2^w)]
    have := Nat.mod_add_div y (2^w)
    have := Nat.two_pow_pos w
    omega
  rw [e, Unary.word_add_mul_pow]

/-- These commands read from the current suffix `d` and return the head to
    the beginning of `p`. Neither word width nor parameter length is code. -/
def addC (c : Bool) : Cmd := adder.write c
def add : Cmd := addC false
def subB (rev c : Bool) : Cmd := (subtractor rev).write c
def sub : Cmd := subB false false
def rsub : Cmd := subB true false

theorem exec_addC (w i : Nat) (c : Bool) :
    Exec p q w (addC c) ⟨d, word w i, []⟩ ⟨p, word w (i + num d + c.toNat), []⟩ := by
  rw [← adder_word]
  exact adder.write_exec c _ _ (by simp)

theorem exec_add (w i : Nat) :
    Exec p q w add ⟨d, word w i, []⟩ ⟨p, word w (i + num d), []⟩ := exec_addC w i false

theorem exec_subB_wrap (w i : Nat) (rev c : Bool) :
    Exec p q w (subB rev c) ⟨d, word w i, []⟩
      ⟨p, word w ((if rev then num d else i) + 2^w -
        ((if rev then i else num d) % 2^w + c.toNat)), []⟩ := by
  rw [← subtractor_word]
  exact (subtractor rev).write_exec c _ _ (by simp)

theorem exec_sub_wrap (w i : Nat) :
    Exec p q w sub ⟨d, word w i, []⟩ ⟨p, word w (i + 2^w - num d % 2^w), []⟩ :=
  exec_subB_wrap w i false false

theorem exec_rsub_wrap (w i : Nat) :
    Exec p q w rsub ⟨d, word w i, []⟩ ⟨p, word w (num d + 2^w - i % 2^w), []⟩ :=
  exec_subB_wrap w i true false

theorem exec_subB (w i : Nat) (rev c : Bool)
    (h : (if rev then i else num d) + c.toNat ≤ (if rev then num d else i)) :
    Exec p q w (subB rev c) ⟨d, word w i, []⟩
      ⟨p, word w ((if rev then num d else i) - ((if rev then i else num d) + c.toNat)), []⟩ := by
  rw [← exact_sub _ _ _ _ h]
  exact exec_subB_wrap w i rev c

theorem exec_sub (w i : Nat) (h : num d ≤ i) :
    Exec p q w sub ⟨d, word w i, []⟩ ⟨p, word w (i - num d), []⟩ :=
  exec_subB w i false false h

theorem exec_rsub (w i : Nat) (h : i ≤ num d) :
    Exec p q w rsub ⟨d, word w i, []⟩ ⟨p, word w (num d - i), []⟩ :=
  exec_subB w i true false h

/-- One complete modular round trip, including overflow of the sum. -/
theorem exec_add_sub (w i : Nat) :
    Exec p q w (.seq add sub) ⟨p, word w i, []⟩ ⟨p, word w i, []⟩ := by
  have h := exec_sub (d := p) (p := p) (q := q) w (i + num p) (by omega)
  rw [Nat.add_sub_cancel] at h
  exact .seq (exec_add w i) h

def reader : Ripple := ⟨fun _ _ y => y, fun _ _ _ => false⟩
def load : Cmd := reader.write false

theorem reader_bits (a d : List Bool) : reader.bits false a d = word a.length (num d) := by
  have hv : num (reader.bits false a d) = num (d.take a.length) := by
    induction a generalizing d with
    | nil => simp [Ripple.bits]
    | cons x a ih =>
      rw [Ripple.bits, num_cons]
      change (digit d).toNat + 2 * num (reader.bits false a d.tail) = _
      rw [ih]
      cases d <;> simp [digit, num_cons]
  have h := Unary.word_num (reader.bits false a d)
  rw [Ripple.length_bits, hv, num_take, Unary.word_mod] at h
  exact h.symm

theorem exec_load (a : List Bool) :
    Exec p q a.length load ⟨d, a, []⟩ ⟨p, word a.length (num d), []⟩ := by
  rw [← reader_bits]
  exact reader.write_exec false _ _ (Nat.le_refl _)

#print axioms exec_addC
#print axioms exec_subB_wrap
#print axioms exec_subB
#print axioms exec_add_sub
#print axioms exec_load

end CCV.Generator.Param
