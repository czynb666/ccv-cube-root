import CCV.Generator.CountTape
import CCV.Generator.UnaryCore

namespace CCV.Generator.Count
open CCV.Replay

variable {p r a : List Bool} {q : Option Bool} {S w : Nat} {body : Cmd}

private def ones : Cmd :=
  .loop (fun v => v.param.isSome) (.act fun _ => ⟨.next, .push true, .keep⟩)

private theorem ones_exec (x : List Bool) (hs : r.length + x.length + a.length ≤ S) :
    Exec p q S ones ⟨r, x, a⟩ ⟨[], block true r.length x, a⟩ := by
  induction r generalizing x with
  | nil => exact .stop rfl (by simpa [Store.cost] using hs)
  | cons _ r ih =>
    rw [List.length_cons, block_last]
    simp only [List.length_cons] at hs
    have h := ih (true :: x) (by simp; omega)
    exact .more rfl (.act (by simp [Store.cost]; omega) h.start_le) h

private theorem block_add (m n : Nat) (x : List Bool) :
    block true (m + n) x = block true m (block true n x) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, block_cons, block_cons true m, ih]

/-- `k` is the fixed number of scans in the code, not a run-time width. -/
def fill (k : Nat) : Cmd := .seq rewind (Unary.copies (.seq ones rewind) k)

theorem fill_exec (k : Nat) (hs : k * p.length + a.length ≤ S) :
    Exec p q S (fill k) ⟨r, [], a⟩ ⟨p, block true (k * p.length) [], a⟩ := by
  refine .seq (rewind_exec (by simp; omega)) ?_
  induction k with
  | zero =>
    rw [Nat.zero_mul]
    exact .skip (by simp [Store.cost]; omega)
  | succ k ih =>
    rw [Nat.succ_mul] at hs ⊢
    rw [Nat.add_comm (k * p.length) p.length, block_add]
    have h := ones_exec (p := p) (r := p) (a := a) (q := q) (S := S)
      (block true (k * p.length) []) (by simp; omega)
    exact .seq (ih (by omega)) (.seq h (rewind_exec h.end_le))

/-- Run at the maximum first, then visit all smaller words, including zero.
    Even at width zero the initial body call is made on the unique empty word. -/
def allWords (k : Nat) (body : Cmd) : Cmd := .seq (fill k) (.seq body (down body))

theorem allWords_exec (k : Nat) (hw : w = k * p.length) (R A : Nat → List Bool)
    (hr : R (2 ^ w) = p) (hs : ∀ i, i < 2 ^ w → w + (A i).length + 1 ≤ S)
    (hb : ∀ i, i < 2 ^ w → Exec p q S body
      ⟨R (i + 1), word w i, A (i + 1)⟩ ⟨R i, word w i, A i⟩) :
    Exec p q S (allWords k body) ⟨r, [], A (2 ^ w)⟩ ⟨R 0, [], A 0⟩ := by
  have hp := Nat.two_pow_pos w
  have hm : 2 ^ w - 1 < 2 ^ w := by omega
  have first := hb _ hm
  rw [Nat.sub_add_cancel hp, hr] at first
  have tail := down_exec R A hm (fun i h => hs i (by omega)) (fun i h => hb i (by omega))
  have h := fill_exec (p := p) (r := r) (a := A (2 ^ w)) (q := q) (S := S) k (by
    rw [← hw]; simpa only [Store.cost, length_word] using first.start_le)
  rw [← hw, ← word_max] at h
  exact .seq h (.seq first tail)

#print axioms fill_exec
#print axioms allWords_exec

end CCV.Generator.Count
