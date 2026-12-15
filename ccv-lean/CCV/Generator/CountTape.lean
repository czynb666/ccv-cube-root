import CCV.Generator.CountLoop

namespace CCV.Generator.Count
open CCV.Replay

variable {p r a : List Bool} {q : Option Bool} {S : Nat} {body : Cmd}

/-- Advance once per successful decrement. EOF is sticky. -/
def seek : Cmd := down (.act fun _ => ⟨.next, .keep, .keep⟩)

theorem seek_exec (addr : List Bool) :
    Exec p q (addr.length + a.length + 1) seek ⟨r, addr, a⟩ ⟨r.drop (num addr), [], a⟩ := by
  obtain ⟨fit, repr⟩ := word_repr addr
  let R (i : Nat) := r.drop (num addr - i)
  have step (i : Nat) (hi : i < num addr) : (R (i + 1)).tail = R i := by
    unfold R
    rw [← List.drop_one, List.drop_drop]
    congr 1 <;> omega
  have h := down_exec (p := p) (q := q) (S := addr.length + a.length + 1)
    (body := .act fun _ => ⟨.next, .keep, .keep⟩) R (fun _ => a) fit
    (fun _ _ => Nat.le_refl _) (by
      intro i hi
      rw [← step i hi]
      have hs : (word addr.length i).length + a.length ≤ addr.length + a.length + 1 := by
        rw [length_word]; omega
      exact .act hs hs)
  simpa only [seek, R, Nat.sub_self, List.drop_zero, Nat.sub_zero, repr] using h

/-- Exact budget for this program, including the empty-address case. -/
theorem seek_budget_iff (addr : List Bool) :
    Exec p q S seek ⟨r, addr, a⟩ ⟨r.drop (num addr), [], a⟩ ↔
      addr.length + a.length + (if addr.isEmpty then 0 else 1) ≤ S := by
  cases addr with
  | nil => exact ⟨fun h => h.start_le, fun hs => .stop rfl hs⟩
  | cons x xs => exact ⟨fun h => down_lower h, fun hs => (seek_exec _).mono hs⟩

/-- A closed program: answer a binary-indexed parameter query as a literal,
    zero-extending the read-only tape. No external index or fuel is used. -/
def readBit : Prog :=
  .pre seek (.branch (fun v => v.param.getD false) (.ret (.lit true)) (.ret (.lit false)))

theorem readBit_done (addr : List Bool) :
    Done p q (addr.length + 1) readBit ⟨p, addr, []⟩ (.lit (p[num addr]?.getD false)) [] := by
  refine .pre (seek_exec (a := []) addr) ?_
  have he : ((p.drop (num addr)).head?).getD false = p[num addr]?.getD false := by simp
  cases h : p[num addr]?.getD false with
  | false => exact .no (he.trans h) (.ret (Nat.zero_le _))
  | true => exact .yes (he.trans h) (.ret (Nat.zero_le _))

def rewind : Cmd := .act fun _ => ⟨.rewind, .keep, .keep⟩

theorem rewind_exec {x : List Bool} (hs : x.length + a.length ≤ S) :
    Exec p q S rewind ⟨r, x, a⟩ ⟨p, x, a⟩ := .act hs hs

private def readOut : Cmd :=
  .loop (fun v => v.param.isSome) (.act fun v => ⟨.next, .keep, .push (v.param.getD false)⟩)

private theorem readOut_exec (x : List Bool) (hs : x.length + r.length + a.length ≤ S) :
    Exec p q S readOut ⟨r, x, a⟩ ⟨[], x, r.reverse ++ a⟩ := by
  induction r generalizing a with
  | nil => exact .stop rfl hs
  | cons b r ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    have h := ih (a := b :: a) (by simp only [List.length_cons] at *; omega)
    exact .more rfl (.act (by simp [Store.cost]; omega) h.start_le) h

/-- Transfer exactly as many cells as there are unread symbols, even if
    the auxiliary stack has further live data immediately underneath. -/
def readBack : Cmd :=
  .loop (fun v => v.param.isSome) (.act fun v => ⟨.next, .push (v.aux.getD false), .pop⟩)

theorem readBack_exec (x y : List Bool) (hy : y.length = r.length)
    (hs : x.length + y.length + a.length ≤ S) :
    Exec p q S readBack ⟨r, x, y ++ a⟩ ⟨[], y.reverse ++ x, a⟩ := by
  induction r generalizing x y with
  | nil =>
    have h : y = [] := List.eq_nil_of_length_eq_zero hy
    subst y
    exact .stop rfl hs
  | cons b r ih =>
    cases y with
    | nil => simp at hy
    | cons c y =>
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      simp only [List.length_cons] at hy hs
      have h := ih (c :: x) y (by omega) (by simp; omega)
      exact .more rfl (.act (by simp [Store.cost]; omega) h.start_le) h

/-- Two passes load the parameter in little-endian order above `x`.
    The second pass uses the head, not a free length register. -/
def load : Cmd := .seq rewind (.seq readOut (.seq rewind (.seq readBack rewind)))

theorem load_exec (x : List Bool) (hs : x.length + p.length + a.length ≤ S) :
    Exec p q S load ⟨r, x, a⟩ ⟨p, p ++ x, a⟩ := by
  have h := readBack_exec (p := p) (r := p) (q := q) (S := S) (a := a)
    x p.reverse (by simp) (by simpa)
  rw [List.reverse_reverse] at h
  refine .seq (rewind_exec (by omega)) (.seq (readOut_exec x hs) ?_)
  exact .seq (rewind_exec h.start_le) (.seq h (rewind_exec h.end_le))

/-- Loop over the half-open interval bounded by the value of the parameter. -/
def forParam (body : Cmd) : Cmd := .seq load (down body)

theorem forParam_exec (R A : Nat → List Bool) (hr : R (num p) = p)
    (hs : ∀ i, i ≤ num p → p.length + (A i).length + 1 ≤ S)
    (hb : ∀ i, i < num p → Exec p q S body
      ⟨R (i + 1), word p.length i, A (i + 1)⟩ ⟨R i, word p.length i, A i⟩) :
    Exec p q S (forParam body) ⟨r, [], A (num p)⟩ ⟨R 0, [], A 0⟩ := by
  obtain ⟨fit, repr⟩ := word_repr p
  have h := down_exec R A fit hs hb
  rw [hr, repr] at h
  refine .seq (load_exec [] ?_) ?_
  · have := hs (num p) (Nat.le_refl _)
    simp; omega
  · rw [List.append_nil]; exact h

#print axioms seek_budget_iff
#print axioms readBit_done
#print axioms load_exec
#print axioms forParam_exec

end CCV.Generator.Count
