import CCV.Generator.Dispatch
import CCV.Generator.UnaryCore

namespace CCV.Generator

open CCV.Replay

def View.swap (v : View) : View := ⟨v.q, v.param, v.aux, v.main⟩
def Store.swap (s : Store) : Store := ⟨s.rest, s.aux, s.main⟩
def Tick.swap (t : Tick) : Tick := ⟨t.move, t.aux, t.main⟩

/-- Swap the roles of the two tapes at *compile time*. -/
def Cmd.swap : Cmd → Cmd
  | .act f => .act fun v => (f v.swap).swap
  | .seq a b => .seq a.swap b.swap
  | .branch f a b => .branch (fun v => f v.swap) a.swap b.swap
  | .loop f a => .loop (fun v => f v.swap) a.swap

theorem Store.swap_le {s : Store} {S : Nat} (h : s.cost ≤ S) : s.swap.cost ≤ S := by
  change s.aux.length + s.main.length ≤ S
  rw [Nat.add_comm]
  exact h

theorem Exec.swap {p : List Bool} {q : Option Bool} {S : Nat} {c : Cmd} {s t : Store}
    (h : Exec p q S c s t) : Exec p q S c.swap s.swap t.swap := by
  induction h with
  | act hs ht => exact .act (Store.swap_le hs) (Store.swap_le ht)
  | seq _ _ ih ik => exact .seq ih ik
  | yes e _ ih => exact .yes e ih
  | no e _ ih => exact .no e ih
  | stop e hs => exact .stop e (Store.swap_le hs)
  | more e _ _ ih ik => exact .more e ih ik

namespace Multiply

open Dispatch

variable {p r : List Bool} {q : Option Bool} {S d j : Nat}

def total (d j : Nat) (x : Bool) := d * x.toNat + j

def bit (d j : Nat) (x : Bool) := decide (total d j x % 2 = 1)

def emit (d j : Nat) (x : Bool) : Cmd :=
  .seq (.act fun _ => ⟨.stay, .push (bit d j x), .pop⟩) (put (total d j x / 2))

def consume (d j : Nat) : Cmd :=
  .branch (fun v => v.aux.getD false) (emit d j true) (emit d j false)

def scan (d : Nat) : Cmd :=
  .seq (.loop (fun v => v.aux.isSome) (select (d-1) (consume d)))
    (select (d-1) (fun _ => .skip))

/-- Shift and add in a single low-to-high pass. The carry is a marked
    prefix, and all of its possible values are statically unrolled. -/
def mul (d : Nat) : Cmd := .seq (Cmd.swap (.seq (put 0) (scan d))) Unary.restore

private theorem carry_lt (hj : j < d) (x : Bool) : total d j x / 2 < d := by
  cases x <;> simp [total] <;> omega

private theorem consume_exec (hj : j < d) (x : Bool) (a b : List Bool)
    (hs : a.length + b.length + 1 + d ≤ S) :
    Exec p q S (consume d j) ⟨r, a, x :: b⟩
      ⟨r, mark (total d j x / 2) (bit d j x :: a), b⟩ := by
  have lt := carry_lt hj x
  have b₀ : a.length + (x :: b).length ≤ S := by rw [List.length_cons]; omega
  have b₁ : (bit d j x :: a).length + b.length ≤ S := by rw [List.length_cons]; omega
  have h : Exec p q S (emit d j x) ⟨r, a, x :: b⟩
      ⟨r, mark (total d j x / 2) (bit d j x :: a), b⟩ :=
    .seq (.act b₀ b₁) (put_exec (a := bit d j x :: a) (b := b)
      (by rw [List.length_cons]; omega))
  cases x
  · exact .no rfl h
  · exact .yes rfl h

private theorem low (x : Bool) (b : List Bool) :
    word (x :: b).length (d * num (x :: b) + j) =
      bit d j x :: word b.length (d * num b + total d j x / 2) := by
  have e : d * num (x :: b) + j = total d j x + d * num b * 2 := by
    rw [num_cons, Nat.mul_add, Nat.mul_comm 2, ← Nat.mul_assoc, total]
    omega
  rw [List.length_cons, e, word, Nat.add_mul_mod_self_right,
    Nat.add_mul_div_right _ _ (by decide), Nat.add_comm _ (d * num b)]
  rfl

private theorem scan_exec (hj : j < d) (a b : List Bool) (hs : a.length + b.length + d ≤ S) :
    Exec p q S (scan d) ⟨r, mark j a, b⟩
      ⟨r, (word b.length (d * num b + j)).reverse ++ a, []⟩ := by
  induction b generalizing a j with
  | nil =>
    simp only [List.length_nil, word, List.reverse_nil, List.nil_append]
    exact .seq (.stop rfl (by simp [Store.cost]; omega))
      (select_exec (by omega) (by simp; omega) (.skip (by simp [Store.cost]; omega)))
  | cons x b ih =>
    rw [List.length_cons] at hs
    have step := consume_exec (p := p) (q := q) (r := r) (S := S) hj x a b (by omega)
    have tail := ih (carry_lt hj x) (bit d j x :: a) (by rw [List.length_cons]; omega)
    rw [low, List.reverse_cons, List.append_assoc, List.singleton_append]
    cases tail with
    | seq loop exit =>
      exact .seq (.more rfl (select_exec (by omega) (by rw [List.length_cons]; omega) step) loop) exit

theorem mul_exec (hd : 0 < d) (w i : Nat) (hs : w + d ≤ S) :
    Exec p q S (mul d) ⟨r, word w i, []⟩ ⟨r, word w (d*i), []⟩ := by
  have h := scan_exec (p := p) (r := r) (q := q) (S := S) hd [] (word w i) (by simpa)
  have e : word w (d * num (word w i)) = word w (d*i) := by
    rw [Unary.num_word_mod, ← Unary.word_mod w (d * (i % 2^w)), Nat.mul_mod_mod, Unary.word_mod]
  rw [length_word, Nat.add_zero, e, List.append_nil] at h
  have prep : Exec p q S (.seq (put 0) (scan d)) ⟨r, [], word w i⟩
      ⟨r, (word w (d*i)).reverse, []⟩ :=
    .seq (put_exec (by simp; omega)) h
  have back := Unary.exec_restore_reverse (p := p) (q := q) (r := r) (S := S) []
    (word w (d*i)) (by simp; omega)
  rw [List.append_nil] at back
  exact .seq prep.swap back

#print axioms Exec.swap
#print axioms mul_exec

end Multiply
end CCV.Generator
