import CCV.Generator.ParamBranch

namespace CCV.Generator.Param
open CCV.Replay

private theorem high_le {w : Nat} {d : List Bool} (h : 0 < num (d.drop w)) :
    2^w ≤ num d := by
  have hm := Nat.mul_le_mul_left (2^w) (show 1 ≤ num (d.drop w) from h)
  rw [Nat.mul_one] at hm
  rw [split_num w d]
  omega

private theorem low_eq {w : Nat} {d : List Bool} (h : ¬ 0 < num (d.drop w)) :
    num (d.take w) = num d := by
  have e := split_num w d
  rw [show num (d.drop w) = 0 by omega, Nat.mul_zero, Nat.add_zero] at e
  exact e.symm

def carry (lo hi : Bool) := lo || hi
def borrow (rev lo hi : Bool) := if hi then !rev else lo

theorem adder_test (c : Bool) (a d : List Bool) :
    adder.test c carry a d = decide (2 ^ a.length ≤ num a + num d + c.toNat) := by
  rw [Ripple.test, add_flag]
  by_cases h : 0 < num (d.drop a.length)
  · have := high_le h
    simp [carry, h, show 2 ^ a.length ≤ num a + num d + c.toNat by omega]
  · simp [carry, h, low_eq h]

theorem subtractor_test (rev c : Bool) (a d : List Bool) :
    (subtractor rev).test c (borrow rev) a d =
      decide ((if rev then num d else num a) < (if rev then num a else num d) + c.toNat) := by
  rw [Ripple.test, sub_flag]
  by_cases h : 0 < num (d.drop a.length)
  · have hd := high_le h
    have ha := num_lt a
    have hc : c.toNat ≤ 1 := by cases c <;> decide
    cases rev <;> simp [borrow, h, show num a < num d + c.toNat by omega,
      show ¬ num d < num a + c.toNat by omega]
  · simp [borrow, h, low_eq h]

private def mismatch : Ripple := ⟨fun _ x _ => x, fun c x y => c || (x ^^ y)⟩

private theorem same_digit (x y : Bool) (i j : Nat) :
    x.toNat + 2 * i = y.toNat + 2 * j ↔ x = y ∧ i = j := by
  constructor
  · intro e; cases x <;> cases y <;> simp at e ⊢ <;> omega
  · rintro ⟨rfl, rfl⟩; rfl

private theorem mismatch_flag (c : Bool) (a d : List Bool) :
    mismatch.flag c a d = false ↔ c = false ∧ num a = num (d.take a.length) := by
  induction a generalizing c d with
  | nil => simp [Ripple.flag]
  | cons x a ih =>
    rw [Ripple.flag, ih, List.length_cons, num_cons, num_take_succ, same_digit]
    cases c <;> cases x <;> cases digit d <;> simp [mismatch]

private theorem mismatch_test (a d : List Bool) :
    mismatch.test false carry a d = decide (num a ≠ num d) := by
  rw [Ripple.test, carry]
  by_cases h : 0 < num (d.drop a.length)
  · have e := Nat.ne_of_lt (Nat.lt_of_lt_of_le (num_lt a) (high_le h))
    rw [decide_eq_true h, Bool.or_true, decide_eq_true e]
  · rw [decide_eq_false h, Bool.or_false]
    have eq := mismatch_flag false a d
    rw [low_eq h, and_iff_right rfl] at eq
    by_cases e : num a = num d
    · rw [eq.mpr e, decide_eq_false (not_not_intro e)]
    · rw [decide_eq_true e]
      cases hf : mismatch.flag false a d with
      | false => exact False.elim (e (eq.mp hf))
      | true => rfl

/-- Comparisons are against the entire unread natural, not just its low bits. -/
inductive Rel where
  | lt | le | eq | ne | ge | gt

namespace Rel

def eval (op : Rel) (x y : Nat) : Bool :=
  match op with
  | .lt => decide (x < y)
  | .le => decide (x ≤ y)
  | .eq => decide (x = y)
  | .ne => decide (x ≠ y)
  | .ge => decide (y ≤ x)
  | .gt => decide (y < x)

private def machine : Rel → Ripple
  | .lt | .le => subtractor false
  | .gt | .ge => subtractor true
  | .eq | .ne => mismatch

private def initial : Rel → Bool
  | .le | .ge => true
  | _ => false

private def combine : Rel → Bool → Bool → Bool
  | .lt | .le => borrow false
  | .gt | .ge => borrow true
  | .eq => fun lo hi => !(carry lo hi)
  | .ne => carry

private theorem le_bit (x y : Nat) : decide (x < y + 1) = decide (x ≤ y) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq, Nat.lt_succ_iff]

private theorem correct (op : Rel) (a d : List Bool) :
    op.machine.preserve.test op.initial op.combine a d = op.eval (num a) (num d) := by
  have e : op.machine.preserve.test op.initial op.combine a d =
      op.machine.test op.initial op.combine a d := by rw [Ripple.test, Ripple.flag_preserve]; rfl
  rw [e]
  cases op with
  | lt => exact subtractor_test false false a d
  | le => exact (subtractor_test false true a d).trans (le_bit (num a) (num d))
  | ge => exact (subtractor_test true true a d).trans (le_bit (num d) (num a))
  | gt => exact subtractor_test true false a d
  | ne => exact mismatch_test a d
  | eq =>
    change (!mismatch.test false carry a d) = decide (num a = num d)
    rw [mismatch_test]
    by_cases h : num a = num d
    · rw [decide_eq_true h, decide_eq_false (not_not_intro h)]; rfl
    · rw [decide_eq_false h, decide_eq_true h]; rfl

def branch (op : Rel) (k : Bool → Cmd) : Cmd :=
  op.machine.preserve.branch op.initial op.combine k

def check (op : Rel) : Cmd := op.machine.preserve.stamped op.initial op.combine

def dispatch (op : Rel) (k : Bool → Prog) : Prog :=
  op.machine.preserve.dispatch op.initial op.combine k

variable {p d a u z : List Bool} {q : Option Bool} {S : Nat}

/-- No extra workspace: the bound for the selected command already suffices. -/
theorem branch_exec (op : Rel) (k : Bool → Cmd)
    (h : Exec p q S (k (op.eval (num a) (num d))) ⟨p, a, []⟩ ⟨u, z, []⟩) :
    Exec p q S (op.branch k) ⟨d, a, []⟩ ⟨u, z, []⟩ := by
  apply Ripple.branch_exec
  rw [correct, Ripple.bits_preserve]
  exact h

theorem check_iff (op : Rel) :
    Exec p q S op.check ⟨d, a, []⟩ ⟨p, a, [op.eval (num a) (num d)]⟩ ↔ a.length + 1 ≤ S := by
  simpa only [check, correct, Ripple.bits_preserve] using
    op.machine.preserve.stamped_iff (p := p) (q := q) (S := S) op.initial op.combine a d

theorem dispatch_done (op : Rel) (k : Bool → Prog) {tag : Tag} {out : List Bool}
    (hs : a.length + 1 ≤ S)
    (h : Done p q S (k (op.eval (num a) (num d))) ⟨p, a, []⟩ tag out) :
    Done p q S (op.dispatch k) ⟨d, a, []⟩ tag out := by
  apply Ripple.dispatch_done _ _ _ _ _ _ hs
  rw [correct, Ripple.bits_preserve]
  exact h

theorem branch_word (op : Rel) (k : Bool → Cmd) {w i : Nat} (hi : i < 2^w)
    (h : Exec p q S (k (op.eval i (num d))) ⟨p, word w i, []⟩ ⟨u, z, []⟩) :
    Exec p q S (op.branch k) ⟨d, word w i, []⟩ ⟨u, z, []⟩ := by
  apply op.branch_exec
  rwa [num_word hi]

theorem check_word_iff (op : Rel) {w i : Nat} (hi : i < 2^w) :
    Exec p q S op.check ⟨d, word w i, []⟩ ⟨p, word w i, [op.eval i (num d)]⟩ ↔ w + 1 ≤ S := by
  simpa only [length_word, num_word hi] using
    op.check_iff (p := p) (q := q) (S := S) (a := word w i) (d := d)

theorem dispatch_word (op : Rel) (k : Bool → Prog) {tag : Tag} {out : List Bool}
    {w i : Nat} (hi : i < 2^w) (hs : w + 1 ≤ S)
    (h : Done p q S (k (op.eval i (num d))) ⟨p, word w i, []⟩ tag out) :
    Done p q S (op.dispatch k) ⟨d, word w i, []⟩ tag out := by
  apply op.dispatch_done k (by simpa)
  rwa [num_word hi]

#print axioms adder_test
#print axioms subtractor_test
#print axioms branch_exec
#print axioms check_iff
#print axioms dispatch_done

end Rel

end CCV.Generator.Param
