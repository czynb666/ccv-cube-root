import CCV.Generator.UnaryCore

namespace CCV.Generator.Unary
open CCV.Replay

/-- A fixed stride of `2^k`: save the low field before carrying or borrowing
    in the high field. Reaching the bottom early leaves the word unchanged. -/
def stride (up : Bool) : Nat → Cmd
  | 0 => propagate up
  | k+1 => .branch (fun v => v.main.isSome)
      (.seq (.act fun v => ⟨.stay, .pop, .push (v.main.getD false)⟩) (stride up k)) restore

variable {p r : List Bool} {q : Option Bool} {S i j : Nat}

theorem exec_stride (up : Bool) (w k : Nat) (ys : List Bool)
    (offset : if up then j = i + 2^k else i = j + 2^k) (hs : w + ys.length ≤ S) :
    Exec p q S (stride up k) ⟨r, word w i, ys⟩ ⟨r, ys.reverse ++ word w j, []⟩ := by
  induction k generalizing w ys i j with
  | zero =>
    have h := exec_propagate (p := p) (q := q) (r := r) (S := S) up (word w i) ys (by simpa)
    rw [Nat.pow_zero] at offset
    cases up with
    | false =>
      change i = j + 1 at offset
      subst i
      rwa [ripple_dec] at h
    | true =>
      change j = i + 1 at offset
      subst j
      rwa [ripple_inc] at h
  | succ k ih =>
    cases w with
    | zero => exact .no rfl (exec_restore [] ys hs)
    | succ w =>
      rw [Nat.pow_succ] at offset
      have low : i % 2 = j % 2 := by cases up <;> simp at offset <;> omega
      have high : if up then j/2 = i/2 + 2^k else i/2 = j/2 + 2^k := by
        cases up <;> simp at offset ⊢ <;> omega
      have t := ih w (decide (i % 2 = 1) :: ys) high (by simp; omega)
      rw [List.reverse_cons, List.append_assoc, List.singleton_append] at t
      simp only [word, ← low]
      exact .yes rfl (.seq (.act (by simp [Store.cost]; omega) t.start_le) t)

theorem exec_addPow (w i k : Nat) :
    Exec p q w (stride true k) ⟨r, word w i, []⟩ ⟨r, word w (i + 2^k), []⟩ :=
  exec_stride true w k [] (i := i) (j := i + 2^k) (by simp) (Nat.le_refl _)

theorem exec_subPow (w i k : Nat) :
    Exec p q w (stride false k) ⟨r, word w (i + 2^k), []⟩ ⟨r, word w i, []⟩ :=
  exec_stride false w k [] (i := i + 2^k) (j := i) (by simp) (Nat.le_refl _)

#print axioms exec_addPow
#print axioms exec_subPow

end CCV.Generator.Unary
