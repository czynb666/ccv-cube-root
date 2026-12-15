import CCV.Generator.UnaryRotate

namespace CCV.Generator.Unary
open CCV.Replay

variable {p r : List Bool} {q : Option Bool} {S : Nat}

/-- The unread part of the tape is a unary count. In contrast to `copies`,
    this program has only one occurrence of the body, for all lengths. -/
def perSymbol (body : Cmd) : Cmd :=
  .loop (fun v => v.param.isSome)
    (.seq body (.act fun _ => ⟨.next, .keep, .keep⟩))

theorem exec_perSymbol {body : Cmd} (x : Nat → List Bool)
    (step : ∀ j d, Exec p q S body ⟨d, x j, []⟩ ⟨d, x (j+1), []⟩) (r : List Bool) :
    Exec p q S (perSymbol body) ⟨r, x 0, []⟩ ⟨[], x r.length, []⟩ := by
  suffices ∀ j d, Exec p q S (perSymbol body) ⟨d, x j, []⟩ ⟨[], x (j + d.length), []⟩ by
    simpa using this 0 r
  intro j d
  induction d generalizing j with
  | nil => exact .stop rfl (step j []).start_le
  | cons b d ih =>
    rw [List.length_cons, show j + (d.length + 1) = j + 1 + d.length by omega]
    have h := step j (b :: d)
    exact .more rfl (.seq h (.act h.end_le h.end_le)) (ih (j+1))

theorem exec_addLength (w i : Nat) :
    Exec p q w (perSymbol inc) ⟨r, word w i, []⟩ ⟨[], word w (i+r.length), []⟩ :=
  exec_perSymbol (fun j => word w (i+j)) (fun j _ => exec_inc w (i+j)) r

theorem exec_subLength (w i : Nat) :
    Exec p q w (perSymbol dec) ⟨r, word w (i+r.length), []⟩ ⟨[], word w i, []⟩ := by
  induction r with
  | nil => exact .stop rfl (by simp [Store.cost])
  | cons b r ih =>
    have h := exec_dec (p := p) (q := q) (r := b :: r) w (i+r.length)
    exact .more rfl (.seq h (.act h.end_le h.end_le)) ih

theorem exec_shlLength (w i : Nat) :
    Exec p q w (perSymbol double) ⟨r, word w i, []⟩ ⟨[], word w (2^r.length*i), []⟩ := by
  have h := exec_perSymbol (body := double) (p := p) (q := q) (S := w)
    (fun j => word w (2^j*i)) (by
      intro j d
      rw [Nat.pow_succ, Nat.mul_comm (2^j) 2, Nat.mul_assoc]
      exact exec_double _ _) r
  simpa only [Nat.pow_zero, Nat.one_mul] using h

theorem exec_shrLength {w i : Nat} (hi : i < 2^w) :
    Exec p q w (perSymbol halve) ⟨r, word w i, []⟩ ⟨[], word w (i / 2^r.length), []⟩ := by
  have h := exec_perSymbol (body := halve) (p := p) (q := q) (S := w)
    (fun j => word w (i / 2^j)) (by
      intro j d
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      exact exec_halve (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hi)) r
  simpa only [Nat.pow_zero, Nat.div_one] using h

theorem exec_sarLength (neg : Bool) {w i : Nat} (hi : i < 2^w) :
    Exec p q (w+1) (perSymbol signHalf) ⟨r, word (w+1) (signedCode neg (w+1) i), []⟩
      ⟨[], word (w+1) (signedCode neg (w+1) (i / 2^r.length)), []⟩ := by
  have h := exec_perSymbol (body := signHalf) (p := p) (q := q) (S := w+1)
    (fun j => word (w+1) (signedCode neg (w+1) (i / 2^j))) (by
      intro j d
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      exact exec_signHalf neg (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hi)) r
  simpa only [Nat.pow_zero, Nat.div_one] using h

#print axioms exec_perSymbol
#print axioms exec_addLength
#print axioms exec_subLength
#print axioms exec_shlLength
#print axioms exec_shrLength
#print axioms exec_sarLength

end CCV.Generator.Unary
