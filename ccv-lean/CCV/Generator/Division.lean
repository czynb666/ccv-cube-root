import CCV.Generator.Dispatch
import CCV.Generator.UnaryCore

namespace CCV.Generator.Division

open CCV.Replay Dispatch

variable {p r : List Bool} {q : Option Bool} {S d w i : Nat} {t : Store}

/-- One stage of long division. Both the old remainder and input bit are
    fixed by branches in `consume`, so arithmetic here is at assembly time. -/
def partialWord (j : Nat) (x : Bool) := x.toNat + 2 * j

def digit (d : Nat) (keep : Bool) (j : Nat) (x : Bool) : Bool :=
  if keep then x else decide (d ≤ partialWord j x)

def emit (d : Nat) (keep : Bool) (j : Nat) (x : Bool) : Cmd :=
  .seq (.act fun _ => ⟨.stay, .push (digit d keep j x), .pop⟩)
    (put (partialWord j x % d))

def consume (d : Nat) (keep : Bool) (j : Nat) : Cmd :=
  .branch (fun v => v.aux.getD false) (emit d keep j true) (emit d keep j false)

def scan (d : Nat) (keep : Bool) : Cmd :=
  .loop (fun v => v.aux.isSome) (select (d-1) (consume d keep))

def start (d : Nat) (keep : Bool) : Cmd :=
  .seq (Unary.collect id) (.seq (put 0) (scan d keep))

def divide (d : Nat) : Cmd := .seq (start d false) (select (d-1) (fun _ => .skip))

/-- A static number of continuations. `keep` chooses whether to hand over
    the original address or its quotient. -/
def route (d : Nat) (keep : Bool) (k : Nat → Prog) : Prog :=
  .pre (start d keep) (finish (d-1) k)

def result (d : Nat) (keep : Bool) (i : Nat) : Nat := if keep then i else i / d

private theorem digit_law (hd : 0 < d) (keep x : Bool) (i : Nat) :
    partialWord (i%d) x % d = partialWord i x % d ∧
    2 * result d keep i + (digit d keep (i%d) x).toNat = result d keep (partialWord i x) := by
  have e : partialWord i x = partialWord (i%d) x + (2 * (i/d)) * d := by
    rw [partialWord, partialWord, Nat.mul_assoc, Nat.mul_comm (i/d)]
    have := Nat.mod_add_div i d
    omega
  refine ⟨by rw [e, Nat.add_mul_mod_self_right], ?_⟩
  cases keep with
  | true => exact Nat.add_comm ..
  | false =>
    have lt := Nat.mod_lt i hd
    have small : partialWord (i%d) x < 2*d := by
      unfold partialWord
      cases x <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    have h : partialWord (i%d) x / d = (decide (d ≤ partialWord (i%d) x)).toNat := by
      by_cases hg : d ≤ partialWord (i%d) x
      · simp only [hg, decide_true, Bool.toNat_true]
        exact Nat.div_eq_of_lt_le (by simpa using hg) small
      · simp [hg, Nat.div_eq_of_lt (Nat.lt_of_not_ge hg)]
    simp only [result, digit, Bool.false_eq_true, ite_false]
    rw [e, Nat.add_mul_div_right _ _ hd, h, Nat.add_comm]

private theorem consume_exec (hd : 0 < d) (keep x : Bool) (j : Nat) (a b : List Bool)
    (hs : a.length + b.length + 1 + d ≤ S) :
    Exec p q S (consume d keep j) ⟨r, a, x :: b⟩
      ⟨r, mark (partialWord j x % d) (digit d keep j x :: a), b⟩ := by
  have lt := Nat.mod_lt (partialWord j x) hd
  have b₀ : a.length + (x :: b).length ≤ S := by rw [List.length_cons]; omega
  have b₁ : (digit d keep j x :: a).length + b.length ≤ S := by rw [List.length_cons]; omega
  have h : Exec p q S (emit d keep j x) ⟨r, a, x :: b⟩
      ⟨r, mark (partialWord j x % d) (digit d keep j x :: a), b⟩ :=
    .seq (.act b₀ b₁) (put_exec (a := digit d keep j x :: a) (b := b)
      (by rw [List.length_cons]; omega))
  cases x
  · exact .no rfl h
  · exact .yes rfl h

private def acc (d : Nat) (keep : Bool) (a : List Bool) :=
  mark (num a % d) (word a.length (result d keep (num a)))

/-- Run over the most significant bits `a` first; an arbitrary suffix `b`
    remains on the auxiliary stack when their last bit has been consumed. -/
private theorem scan_prefix (hd : 0 < d) (keep : Bool) (a b : List Bool)
    (hs : a.length + b.length + d ≤ S)
    (h : Exec p q S (scan d keep) ⟨r, acc d keep a, b⟩ t) :
    Exec p q S (scan d keep) ⟨r, mark 0 [], a.reverse ++ b⟩ t := by
  induction a generalizing b with
  | nil => simpa [acc, word] using h
  | cons x a ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [List.length_cons] at hs
    refine ih (x :: b) (by rw [List.length_cons]; omega) (.more rfl ?_ h)
    have lt := Nat.mod_lt (num a) hd
    obtain ⟨hm, hq⟩ := digit_law hd keep x (num a)
    change Exec _ _ _ _ ⟨r, mark (num a % d) _, x :: b⟩ ⟨r, acc d keep (x :: a), b⟩
    refine select_exec (by omega) (by rw [length_word, List.length_cons]; omega) ?_
    change Exec _ _ _ _ _ ⟨r, mark (partialWord (num a) x % d)
      (word (a.length+1) (result d keep (partialWord (num a) x))), b⟩
    rw [← hm, ← hq, Unary.word_cons]
    exact consume_exec hd keep x _ _ _ (by rw [length_word]; omega)

theorem start_exec (hd : 0 < d) (keep : Bool) (hi : i < 2 ^ w) (hs : w + d ≤ S) :
    Exec p q S (start d keep) ⟨r, word w i, []⟩
      ⟨r, mark (i%d) (word w (result d keep i)), []⟩ := by
  refine .seq (Unary.exec_reverse _ (by rw [length_word]; omega)) (.seq (put_exec ?_) ?_)
  · simp only [List.length_nil, List.length_reverse, length_word]; omega
  · have h : Exec p q S (scan d keep) ⟨r, acc d keep (word w i), []⟩
        ⟨r, mark (i%d) (word w (result d keep i)), []⟩ := by
      rw [acc, num_word hi, length_word]
      have := Nat.mod_lt i hd
      exact .stop rfl (by simp [Store.cost]; omega)
    simpa only [List.append_nil] using scan_prefix hd keep (word w i) [] (by simpa) h

theorem divide_exec (hd : 0 < d) (hi : i < 2 ^ w) (hs : w + d ≤ S) :
    Exec p q S (divide d) ⟨r, word w i, []⟩ ⟨r, word w (i/d), []⟩ := by
  have := Nat.mod_lt i hd
  exact .seq (start_exec hd false hi hs) (select_exec (by omega) (by simp; omega)
    (.skip (by simp [Store.cost]; omega)))

theorem route_done {tag : Tag} {out : List Bool} {k : Nat → Prog} (hd : 0 < d)
    (keep : Bool) (hi : i < 2 ^ w) (hs : w + d ≤ S)
    (hk : Done p q S (k (i%d)) ⟨r, word w (result d keep i), []⟩ tag out) :
    Done p q S (route d keep k) ⟨r, word w i, []⟩ tag out := by
  have := Nat.mod_lt i hd
  exact .pre (start_exec hd keep hi hs) (finish_done (by omega) (by simp; omega) hk)

#print axioms start_exec
#print axioms divide_exec
#print axioms route_done

end CCV.Generator.Division
