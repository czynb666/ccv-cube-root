import CCV.Generator.Code
import CCV.Generator.CountBits

namespace CCV.Generator.Count
open CCV.Replay

/- The auxiliary stack may already hold data for the body. Push one marker
   above it, then move one zero per tick until a one or the bottom is seen. -/
private def peel : Cmd :=
  .loop (fun v => v.main == some false) (.act fun _ => ⟨.stay, .pop, .push false⟩)

private def borrow : Cmd :=
  .seq (.act fun _ => ⟨.stay, .keep, .push true⟩) peel

private def flip : Cmd :=
  .seq (.act fun _ => ⟨.stay, .pop, .keep⟩) (.act fun _ => ⟨.stay, .push false, .keep⟩)

private def put (save : Bool) : Gen.Edit := if save then .push true else .keep

private def unload (save : Bool) : Cmd :=
  .loop (fun v => v.aux == some false) (.act fun _ => ⟨.stay, put save, .pop⟩)

private def release (save : Bool) : Cmd :=
  .seq (unload save) (.act fun _ => ⟨.stay, .keep, .pop⟩)

private def attempt (body : Cmd) : Cmd :=
  .seq borrow (.branch (fun v => v.main.isSome)
    (.seq flip (.seq (release true) body)) (release false))

/-- On a main word for `n`, call `body` at `n-1, ..., 0`, then free the
    word. Underflow discards the pending zeroes, never calling `body`.
    A zero-width counter is already free. No width occurs in this command. -/
def down (body : Cmd) : Cmd := .loop (fun v => v.main.isSome) (attempt body)

variable {p : List Bool} {q : Option Bool} {S w n : Nat} {body : Cmd}
  {r a : List Bool} {t : Store}

private theorem peel_exec (xs ys : List Bool) (k : Nat)
    (hx : (xs.head? == some false) = false) (hs : k + xs.length + ys.length ≤ S) :
    Exec p q S peel ⟨r, block false k xs, ys⟩ ⟨r, xs, block false k ys⟩ := by
  induction k generalizing ys with
  | zero => exact .stop hx (by simpa [Store.cost] using hs)
  | succ k ih =>
    rw [block_cons, block_last false k ys]
    have hb : k + xs.length + (false :: ys).length ≤ S := by simp; omega
    refine .more rfl (.act ?_ ?_) (ih (false :: ys) hb)
    · simp [Store.cost]; omega
    · change (block false k xs).length + (false :: ys).length ≤ S
      rw [block_length]; exact hb

private theorem borrow_exec (xs : List Bool) (k : Nat)
    (hx : (xs.head? == some false) = false) (hs : k + xs.length + a.length + 1 ≤ S) :
    Exec p q S borrow ⟨r, block false k xs, a⟩ ⟨r, xs, block false k (true :: a)⟩ := by
  have h := peel_exec (p := p) (q := q) (S := S) (r := r) xs (true :: a) k hx hs
  exact .seq (.act (by simp [Store.cost]; omega) h.start_le) h

private theorem flip_exec (xs ys : List Bool) (hs : xs.length + 1 + ys.length ≤ S) :
    Exec p q S flip ⟨r, true :: xs, ys⟩ ⟨r, false :: xs, ys⟩ := by
  have h : xs.length + ys.length ≤ S := by omega
  exact .seq (.act hs h) (.act h hs)

private theorem unload_exec (save : Bool) (xs : List Bool) (k : Nat)
    (hs : xs.length + k + a.length + 1 ≤ S) :
    Exec p q S (unload save) ⟨r, xs, block false k (true :: a)⟩
      ⟨r, if save then block true k xs else xs, true :: a⟩ := by
  induction k generalizing xs with
  | zero =>
    simp only [block_zero, ite_self]
    exact .stop rfl hs
  | succ k ih =>
    rw [block_cons, block_last]
    have h := ih ((put save).apply xs) (by cases save <;> simp [put, Gen.Edit.apply] <;> omega)
    have e : (if save then block true k ((put save).apply xs) else (put save).apply xs) =
        (if save then block true k (true :: xs) else xs) := by cases save <;> rfl
    rw [e] at h
    exact .more rfl (.act (by simp [Store.cost]; omega) h.start_le) h

private theorem release_exec (save : Bool) (xs : List Bool) (k : Nat)
    (hs : xs.length + k + a.length + 1 ≤ S) :
    Exec p q S (release save) ⟨r, xs, block false k (true :: a)⟩
      ⟨r, if save then block true k xs else xs, a⟩ := by
  have h := unload_exec (p := p) (q := q) (r := r) save xs k hs
  refine .seq h (.act h.end_le ?_)
  change (if save then block true k xs else xs).length + a.length ≤ S
  cases save <;> simp <;> omega

private theorem attempt_pos (hi : n + 1 < 2 ^ w) (hs : w + a.length + 1 ≤ S)
    (hb : Exec p q S body ⟨r, word w n, a⟩ t) :
    Exec p q S (attempt body) ⟨r, word w (n + 1), a⟩ t := by
  obtain ⟨k, xs, hin, hout⟩ := borrow_shape hi
  have hw := congrArg List.length hin
  simp only [length_word, block_length, List.length_cons] at hw
  rw [hout] at hb
  rw [hin]
  refine .seq (borrow_exec _ k rfl (by simp; omega)) (.yes rfl ?_)
  refine .seq (flip_exec xs _ (by simp; omega)) ?_
  exact .seq (release_exec true (false :: xs) k (by simp; omega)) hb

private theorem attempt_zero (hs : w + a.length + 1 ≤ S) :
    Exec p q S (attempt body) ⟨r, word w 0, a⟩ ⟨r, [], a⟩ := by
  rw [word_zero]
  refine .seq (borrow_exec [] w rfl hs) (.no rfl ?_)
  exact release_exec false [] w (by simp; omega)

/-- Entry at zero performs no body call, regardless of its semantics. -/
theorem down_zero (hs : w + a.length + 1 ≤ S) :
    Exec p q S (down body) ⟨r, word w 0, a⟩ ⟨r, [], a⟩ := by
  cases w with
  | zero => exact .stop rfl (by simp [Store.cost, word]; omega)
  | succ w =>
    exact .more rfl (attempt_zero hs) (.stop rfl (by simp [Store.cost]; omega))

/-- One successful iteration with the already decremented word exposed
    to the body; its private auxiliary data and head state are intact. -/
theorem down_succ {u : Store} (hi : n + 1 < 2 ^ w) (hs : w + a.length + 1 ≤ S)
    (hb : Exec p q S body ⟨r, word w n, a⟩ u) (ht : Exec p q S (down body) u t) :
    Exec p q S (down body) ⟨r, word w (n + 1), a⟩ t := by
  cases w with
  | zero => simp at hi
  | succ w => exact .more rfl (attempt_pos hi hs hb) ht

/-- The marker really is allocated, even on a zero-valued nonempty word. -/
theorem down_lower {x : Bool} {xs : List Bool}
    (h : Exec p q S (down body) ⟨r, x :: xs, a⟩ t) :
    (x :: xs).length + a.length + 1 ≤ S := by
  cases h with
  | stop e _ => cases e
  | more _ step _ =>
    cases step with
    | seq first _ =>
      cases first with
      | seq mark _ =>
        cases mark with
        | act _ ht => exact ht

/-- `P i` relates the cursor and private stack just before decrementing `i`.
    The body may change both, or use both stacks temporarily, provided it
    returns the exposed counter intact. Its own intermediate costs are charged. -/
theorem down_inv (P : Nat → List Bool → List Bool → Prop)
    (hi : n < 2 ^ w) (hinit : P n r a)
    (hs : ∀ i, i ≤ n → ∀ u b, P i u b → w + b.length + 1 ≤ S)
    (hb : ∀ i, i < n → ∀ u b, P (i + 1) u b → ∃ u' b',
      Exec p q S body ⟨u, word w i, b⟩ ⟨u', word w i, b'⟩ ∧ P i u' b') :
    ∃ u b, Exec p q S (down body) ⟨r, word w n, a⟩ ⟨u, [], b⟩ ∧ P 0 u b := by
  induction n generalizing r a with
  | zero => exact ⟨r, a, down_zero (hs 0 (Nat.le_refl _) r a hinit), hinit⟩
  | succ n ih =>
    obtain ⟨u, b, step, inv⟩ := hb n (Nat.lt_succ_self _) r a hinit
    obtain ⟨u', b', tail, out⟩ := ih (by omega) inv
      (fun i e => hs i (by omega)) (fun i e => hb i (by omega))
    exact ⟨u', b', down_succ hi (hs _ (Nat.le_refl _) r a hinit) step tail, out⟩

/-- Explicit trace form. The functions `R,A` are proof witnesses, not code. -/
theorem down_exec (R A : Nat → List Bool) (hi : n < 2 ^ w)
    (hs : ∀ i, i ≤ n → w + (A i).length + 1 ≤ S)
    (hb : ∀ i, i < n → Exec p q S body
      ⟨R (i + 1), word w i, A (i + 1)⟩ ⟨R i, word w i, A i⟩) :
    Exec p q S (down body) ⟨R n, word w n, A n⟩ ⟨R 0, [], A 0⟩ := by
  have h := down_inv (body := body) (p := p) (q := q) (S := S)
    (fun i u b => u = R i ∧ b = A i) hi (r := R n) (a := A n) ⟨rfl, rfl⟩
    (by rintro i e _ _ ⟨rfl, rfl⟩; exact hs i e)
    (by rintro i e _ _ ⟨rfl, rfl⟩; exact ⟨_, _, hb i e, rfl, rfl⟩)
  obtain ⟨_, _, he, rfl, rfl⟩ := h
  exact he

#print axioms down_lower
#print axioms down_inv
#print axioms down_exec

end CCV.Generator.Count
