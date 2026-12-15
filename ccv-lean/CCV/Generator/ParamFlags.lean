import CCV.Generator.ParamArith
import CCV.Generator.ParamCompare

namespace CCV.Generator.Param
open CCV.Replay

variable {p d : List Bool} {q : Option Bool} {S : Nat}

/-- The result wraps at word width, but the flag tests the full parameter,
    including any nonzero high part. -/
def addFlag (c : Bool) : Cmd := adder.stamped c carry
def subFlag (rev c : Bool) : Cmd := (subtractor rev).stamped c (borrow rev)

theorem exec_addFlag_iff (w i : Nat) (c : Bool) :
    Exec p q S (addFlag c) ⟨d, word w i, []⟩
      ⟨p, word w (i + num d + c.toNat), [decide (2^w ≤ i % 2^w + num d + c.toNat)]⟩ ↔
    w + 1 ≤ S := by
  simpa only [addFlag, adder_word, adder_test, length_word, Unary.num_word_mod] using
    adder.stamped_iff (p := p) (q := q) (S := S) c carry (word w i) d

theorem exec_subFlag_iff (w i : Nat) (rev c : Bool) :
    Exec p q S (subFlag rev c) ⟨d, word w i, []⟩
      ⟨p, word w ((if rev then num d else i) + 2^w -
          ((if rev then i else num d) % 2^w + c.toNat)),
        [decide ((if rev then num d else i % 2^w) <
          (if rev then i % 2^w else num d) + c.toNat)]⟩ ↔ w + 1 ≤ S := by
  simpa only [subFlag, subtractor_word, subtractor_test, length_word, Unary.num_word_mod] using
    (subtractor rev).stamped_iff (p := p) (q := q) (S := S) c (borrow rev) (word w i) d

/-- Append the outgoing state as a new most significant bit. -/
def Ripple.wide (r : Ripple) (c : Bool) : Cmd :=
  .seq (r.forward c (fun b => .act fun _ => ⟨.stay, .keep, .push b⟩)) restoreRewind

theorem Ripple.wide_iff (r : Ripple) (c : Bool) (a d : List Bool) :
    Exec p q S (r.wide c) ⟨d, a, []⟩ ⟨p, r.bits c a d ++ [r.flag c a d], []⟩ ↔
      a.length + 1 ≤ S := by
  constructor
  · intro h; simpa [Store.cost] using h.end_le
  intro hs
  have back := restoreRewind_exec (p := p) (q := q) (S := S) (d.drop a.length)
    (r.bits c a d ++ [r.flag c a d]) (by simpa)
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at back
  refine .seq (r.forward_exec c _ a [] d (Nat.le_of_succ_le hs) rfl ?_) back
  rw [List.append_nil]
  exact .act (by simp [Store.cost]; omega) back.start_le

def addWide (c : Bool) : Cmd := adder.wide c

theorem exec_addWide_iff (w i : Nat) (c : Bool) :
    Exec p q S (addWide c) ⟨d, word w i, []⟩
      ⟨p, word (w+1) (i % 2^w + num d % 2^w + c.toNat), []⟩ ↔ w + 1 ≤ S := by
  have h := add_balance c (word w i) d
  rw [length_word, num_take, Unary.num_word_mod, Nat.mul_comm (2^w)] at h
  have lt := num_lt (adder.bits c (word w i) d)
  rw [Ripple.length_bits, length_word] at lt
  have e := Unary.word_num (adder.bits c (word w i) d)
  rw [Ripple.length_bits, length_word] at e
  rw [← h, Unary.word_fill_high _ lt, e]
  simpa only [length_word, addWide] using
    adder.wide_iff (p := p) (q := q) (S := S) c (word w i) d

theorem exec_addWide {w i : Nat} (c : Bool) (hi : i < 2^w) (hd : num d < 2^w) :
    Exec p q (w+1) (addWide c) ⟨d, word w i, []⟩ ⟨p, word (w+1) (i + num d + c.toNat), []⟩ := by
  simpa only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hd] using
    (exec_addWide_iff (p := p) (q := q) (d := d) w i c).mpr (Nat.le_refl _)

#print axioms exec_addFlag_iff
#print axioms exec_subFlag_iff
#print axioms exec_addWide_iff
#print axioms exec_addWide

end CCV.Generator.Param
