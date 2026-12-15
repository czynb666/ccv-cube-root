import CCV.Generator.CountRange
import CCV.Generator.ParamFlags
import CCV.Generator.Transfer

namespace CCV.Generator.Register

open CCV.Replay Param

variable {p r a : List Bool} {q : Option Bool} {k S w i : Nat}

/-- `k` is a fixed number of sweeps. Restore only the newly written bits,
    leaving the caller's arbitrary suffix `a` on the auxiliary tape. -/
def back : Nat → Cmd
  | 0 => Count.rewind
  | k+1 => .seq Count.rewind (.seq Count.readBack (back k))

theorem back_exec (x y : List Bool) (hy : y.length = k*p.length)
    (hs : x.length + y.length + a.length ≤ S) :
    Exec p q S (back k) ⟨r, x, y ++ a⟩ ⟨p, y.reverse ++ x, a⟩ := by
  induction k generalizing r x y with
  | zero =>
    rw [Nat.zero_mul] at hy
    rw [List.eq_nil_of_length_eq_zero hy]
    exact Count.rewind_exec (by simp; omega)
  | succ k ih =>
    rw [Nat.succ_mul] at hy
    let first := y.take p.length
    let rest := y.drop p.length
    have hf : first.length = p.length := by simp [first]; omega
    have hr : rest.length = k * p.length := by simp [rest]; omega
    have e : y = first ++ rest := (List.take_append_drop p.length y).symm
    rw [e, List.append_assoc, List.reverse_append, List.append_assoc]
    have h := Count.readBack_exec (p := p) (q := q) (S := S) (a := rest ++ a) x first hf
      (by rw [List.length_append]; omega)
    exact .seq (Count.rewind_exec h.start_le) (.seq h
      (ih (first.reverse ++ x) rest hr (by simp only [List.length_append, List.length_reverse]; omega)))

def zeros : Cmd := .loop (fun v => v.param.isSome) (.act fun _ => ⟨.next, .keep, .push false⟩)

private theorem zeros_exec (x : List Bool) (hs : x.length+r.length+a.length ≤ S) :
    Exec p q S zeros ⟨r, x, a⟩ ⟨[], x, Count.block false r.length a⟩ := by
  induction r generalizing a with
  | nil => exact .stop rfl hs
  | cons b r ih =>
    rw [List.length_cons, Count.block_last]
    have h := ih (a := false :: a) (by simp at hs ⊢; omega)
    exact .more rfl (.act (by simp [Store.cost] at *; omega) h.start_le) h

def seed : Nat → Cmd
  | 0 => Count.rewind
  | k+1 => .seq (seed k) (.seq zeros Count.rewind)

theorem seed_exec (x : List Bool) (hw : w = k*p.length) (hs : x.length + w ≤ S) :
    Exec p q S (seed k) ⟨r, x, []⟩ ⟨p, x, word w 0⟩ := by
  subst w
  induction k with
  | zero => rw [Nat.zero_mul] at hs ⊢; exact Count.rewind_exec hs
  | succ k ih =>
    rw [Nat.succ_mul] at hs ⊢
    have h := zeros_exec (p := p) (q := q) (S := S) (r := p) (a := word (k*p.length) 0)
      x (by rw [length_word]; omega)
    refine .seq (ih (by omega)) (.seq h ?_)
    rw [Nat.add_comm (k*p.length), Unary.word_split, Nat.zero_div, Count.word_zero p.length]
    simp only [Count.block, List.append_nil]
    exact Count.rewind_exec (by simp; omega)

private def stamp (b : Bool) : Cmd := .act fun _ => ⟨.stay, .keep, .push b⟩

private def endStep (k : Nat) (next : Cmd) : Cmd :=
  .seq (.act fun _ => ⟨.stay, .keep, .pop⟩) (.seq (back k) next)

def applyReg (k : Nat) (op : Ripple) (c : Bool) (next : Bool → Cmd) : Cmd :=
  .seq (op.forward c stamp) (.branch (fun v => v.aux.getD false)
    (endStep k (next true)) (endStep k (next false)))

/-- The returned flag selects a static continuation after the head and
    data have been restored. The flag itself is charged an extra cell. -/
theorem apply_exec (op : Ripple) (c : Bool) (next : Bool → Cmd) (x : List Bool)
    {t : Store} (hw : x.length = k*p.length) (hs : x.length + a.length + 1 ≤ S)
    (hk : Exec p q S (next (op.flag c x r)) ⟨p, op.bits c x r, a⟩ t) :
    Exec p q S (applyReg k op c next) ⟨r, x, a⟩ t := by
  let y := op.bits c x r
  let bit := op.flag c x r
  have hy : y.length = x.length := op.length_bits ..
  have put : Exec p q S (stamp bit) ⟨r.drop x.length, [], y.reverse ++ a⟩
      ⟨r.drop x.length, [], bit :: (y.reverse ++ a)⟩ :=
    .act (by simp [Store.cost, hy]; omega)
      (show 0 + (bit :: (y.reverse ++ a)).length ≤ S by simp [hy]; omega)
  have hb := back_exec (p := p) (r := r.drop x.length) (q := q) (k := k) (a := a)
    (S := S) [] y.reverse (by simp [hy, hw]) (by simp [hy]; omega)
  rw [List.reverse_reverse, List.append_nil] at hb
  have h : Exec p q S (endStep k (next bit)) ⟨r.drop x.length, [], bit :: (y.reverse ++ a)⟩ t :=
    .seq (.act put.end_le hb.start_le) (.seq hb hk)
  refine .seq (op.forward_exec c stamp x a r (by omega) rfl put) ?_
  cases e : bit <;> rw [e] at h
  · exact .no rfl h
  · exact .yes rfl h

def add (k : Nat) (c : Bool) : Cmd := applyReg k adder c (fun _ => .skip)

theorem add_exec (c : Bool) (i : Nat) (hw : w = k*p.length) (hs : w+a.length+1 ≤ S) :
    Exec p q S (add k c) ⟨r, word w i, a⟩ ⟨p, word w (i + num r + c.toNat), a⟩ := by
  rw [← adder_word]
  apply apply_exec adder c _ _ (by simpa) (by simpa)
  exact .skip (by simp [Store.cost]; omega)

#print axioms back_exec
#print axioms seed_exec
#print axioms apply_exec
#print axioms add_exec

end CCV.Generator.Register
