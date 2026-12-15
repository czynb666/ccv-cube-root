import CCV.Generator.Code
import CCV.Generator.UnaryBits

namespace CCV.Generator.Unary
open CCV.Replay

variable {p r : List Bool} {q : Option Bool} {S : Nat}

/-- Any width-budget execution in this interface has the least possible budget. -/
theorem budget_iff {w i : Nat} {c : Cmd} {t : Store}
    (h : Exec p q w c ⟨r, word w i, []⟩ t) :
    Exec p q S c ⟨r, word w i, []⟩ t ↔ w ≤ S := by
  exact ⟨fun e => by simpa [Store.cost] using e.start_le, h.mono⟩

/-- The index specifies the static number of copies of `c` in the program. -/
def copies (c : Cmd) : Nat → Cmd
  | 0 => .skip
  | k+1 => .seq (copies c k) c

theorem exec_copies {c : Cmd} (s : Nat → Store) (h0 : (s 0).cost ≤ S)
    (step : ∀ k, Exec p q S c (s k) (s (k+1))) (k : Nat) :
    Exec p q S (copies c k) (s 0) (s k) := by
  induction k with
  | zero => exact .skip h0
  | succ k ih => exact .seq ih (step k)

def toAux (b : Bool) : Cmd := .act (fun _ => ⟨.stay, .pop, .push b⟩)

def collect (f : Bool → Bool) : Cmd :=
  .loop (fun v => v.main.isSome)
    (.act (fun v => ⟨.stay, .pop, .push (f (v.main.getD false))⟩))

def restore : Cmd :=
  .loop (fun v => v.aux.isSome)
    (.act (fun v => ⟨.stay, .push (v.aux.getD false), .pop⟩))

theorem exec_collect (f : Bool → Bool) (xs ys : List Bool) (h : xs.length + ys.length ≤ S) :
    Exec p q S (collect f) ⟨r, xs, ys⟩ ⟨r, [], (xs.map f).reverse ++ ys⟩ := by
  induction xs generalizing ys with
  | nil => exact .stop rfl h
  | cons b xs ih =>
    have ht : xs.length + (f b :: ys).length ≤ S := by
      simp only [List.length_cons] at *; omega
    rw [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact .more rfl (.act h ht) (ih (f b :: ys) ht)

theorem exec_restore (xs ys : List Bool) (h : xs.length + ys.length ≤ S) :
    Exec p q S restore ⟨r, xs, ys⟩ ⟨r, ys.reverse ++ xs, []⟩ := by
  induction ys generalizing xs with
  | nil => exact .stop rfl h
  | cons b ys ih =>
    have ht : (b :: xs).length + ys.length ≤ S := by
      simp only [List.length_cons] at *; omega
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact .more rfl (.act h ht) (ih (b :: xs) ht)

theorem exec_reverse (xs : List Bool) (h : xs.length ≤ S) :
    Exec p q S (collect id) ⟨r, xs, []⟩ ⟨r, [], xs.reverse⟩ := by
  simpa using (exec_collect (p := p) (q := q) (r := r) id xs [] (S := S) h)

theorem exec_restore_reverse (xs ys : List Bool) (h : xs.length + ys.length ≤ S) :
    Exec p q S restore ⟨r, xs, ys.reverse⟩ ⟨r, ys ++ xs, []⟩ := by
  simpa using (exec_restore (p := p) (q := q) (r := r) xs ys.reverse (S := S) (by simpa))

def mapBits (f : Bool → Bool) : Cmd := .seq (collect f) restore

theorem exec_mapBits (f : Bool → Bool) (xs : List Bool) :
    Exec p q xs.length (mapBits f) ⟨r, xs, []⟩ ⟨r, xs.map f, []⟩ := by
  refine .seq (exec_collect f xs [] (Nat.le_refl _)) ?_
  simp only [List.append_nil]
  simpa using (exec_restore_reverse (p := p) (q := q) (r := r) [] (xs.map f)
    (S := xs.length) (by simp))

/-- Transfer the propagating run, flip the first other bit if present, and restore.
    No special sentinel is needed: the empty main stack ends a full-width carry. -/
def propagate (c : Bool) : Cmd :=
  .seq (.loop (fun v => v.main == some c) (toAux (!c)))
    (.seq (.branch (fun v => v.main.isSome) (toAux c) .skip) restore)

theorem exec_propagate (c : Bool) (xs ys : List Bool) (h : xs.length + ys.length ≤ S) :
    Exec p q S (propagate c) ⟨r, xs, ys⟩ ⟨r, ys.reverse ++ ripple c xs, []⟩ := by
  induction xs generalizing ys with
  | nil => exact .seq (.stop rfl h) (.seq (.no rfl (.skip h)) (exec_restore [] ys h))
  | cons b xs ih =>
    have ht (v : Bool) : xs.length + (v :: ys).length ≤ S := by
      simp only [List.length_cons] at *; omega
    by_cases e : b = c
    · subst b
      cases ih ((!c) :: ys) (ht _) with
      | seq loop exit =>
        rw [List.reverse_cons, List.append_assoc, List.singleton_append] at exit
        simp only [ripple, ite_true]
        exact .seq (.more (by simp [Store.view]) (.act h (ht _)) loop) exit
    · have back := exec_restore (p := p) (r := r) (q := q) xs (c :: ys) (ht _)
      rw [List.reverse_cons, List.append_assoc, List.singleton_append] at back
      rw [ripple, ite_eq_right e]
      exact .seq (.stop (by simp [Store.view, e]) h) (.seq (.yes rfl (.act h (ht c))) back)

def inc : Cmd := propagate true
def dec : Cmd := propagate false

theorem exec_inc (w i : Nat) :
    Exec p q w inc ⟨r, word w i, []⟩ ⟨r, word w (i+1), []⟩ := by
  rw [← ripple_inc]
  exact exec_propagate true (word w i) [] (by simp)

theorem exec_dec (w i : Nat) :
    Exec p q w dec ⟨r, word w (i+1), []⟩ ⟨r, word w i, []⟩ := by
  have h := exec_propagate (p := p) (q := q) (r := r) (S := w) false (word w (i+1)) [] (by simp)
  rw [ripple_dec] at h
  exact h

theorem exec_dec_wrap (w i : Nat) :
    Exec p q w dec ⟨r, word w i, []⟩ ⟨r, word w (i + 2^w - 1), []⟩ := by
  have h := exec_dec (p := p) (r := r) (q := q) w (i + 2^w - 1)
  rw [Nat.sub_add_cancel (by have := Nat.two_pow_pos w; omega), word_add_pow] at h
  exact h

def addConst (k : Nat) : Cmd := copies inc k
def subConst (k : Nat) : Cmd := copies dec k

theorem exec_addConst (w i k : Nat) :
    Exec p q w (addConst k) ⟨r, word w i, []⟩ ⟨r, word w (i+k), []⟩ :=
  exec_copies (fun j => ⟨r, word w (i+j), []⟩) (by simp [Store.cost])
    (fun j => exec_inc w (i+j)) k

theorem exec_subConst (w i k : Nat) :
    Exec p q w (subConst k) ⟨r, word w (i+k), []⟩ ⟨r, word w i, []⟩ := by
  induction k generalizing i with
  | zero => exact .skip (by simp [Store.cost])
  | succ k ih =>
    rw [show i+(k+1) = i+1+k by omega]
    exact .seq (ih (i+1)) (exec_dec w i)

theorem exec_subConst_wrap (w i k : Nat) :
    Exec p q w (subConst k) ⟨r, word w i, []⟩ ⟨r, word w (i + 2^w - k % 2^w), []⟩ := by
  have e : i + 2^w - k % 2^w + k = i + (k / 2^w + 1) * 2^w := by
    rw [Nat.succ_mul, Nat.mul_comm (k / 2^w)]
    have := Nat.mod_lt k (Nat.two_pow_pos w)
    have := Nat.mod_add_div k (2^w)
    omega
  have h := exec_subConst (p := p) (q := q) (r := r) w (i + 2^w - k % 2^w) k
  rw [e, word_add_mul_pow] at h
  exact h

#print axioms budget_iff
#print axioms exec_inc
#print axioms exec_dec
#print axioms exec_dec_wrap
#print axioms exec_addConst
#print axioms exec_subConst
#print axioms exec_subConst_wrap

end CCV.Generator.Unary
