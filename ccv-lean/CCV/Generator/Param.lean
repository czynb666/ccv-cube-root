import CCV.Generator.ParamMod

namespace CCV.Generator.Param
open CCV.Replay

variable {p : List Bool} {q : Option Bool} {w i : Nat}

/-- Return the parameter if the selected relation holds, else keep the word. -/
def select (op : Rel) : Cmd := op.branch (fun b => if b then load else .skip)

theorem exec_select (op : Rel) (hi : i < 2^w) :
    Exec p q w (select op) ⟨p, word w i, []⟩
      ⟨p, word w (if op.eval i (num p) then num p else i), []⟩ := by
  apply op.branch_word _ hi
  cases op.eval i (num p) with
  | false => exact .skip (by simp [Store.cost])
  | true =>
    have h := exec_load (d := p) (p := p) (q := q) (word w i)
    rw [length_word] at h
    exact h

theorem exec_min (hi : i < 2^w) :
    Exec p q w (select .ge) ⟨p, word w i, []⟩ ⟨p, word w (min i (num p)), []⟩ := by
  have h := exec_select (p := p) (q := q) .ge hi
  have e : (if Rel.ge.eval i (num p) then num p else i) = min i (num p) := by
    simp only [Rel.eval, decide_eq_true_eq]; split <;> omega
  rwa [e] at h

theorem exec_max (hi : i < 2^w) :
    Exec p q w (select .le) ⟨p, word w i, []⟩ ⟨p, word w (max i (num p)), []⟩ := by
  have h := exec_select (p := p) (q := q) .le hi
  have e : (if Rel.le.eval i (num p) then num p else i) = max i (num p) := by
    simp only [Rel.eval, decide_eq_true_eq]; split <;> omega
  rwa [e] at h

def absDiff : Cmd := Rel.lt.branch (fun b => if b then rsub else sub)

theorem exec_absDiff (hi : i < 2^w) :
    Exec p q w absDiff ⟨p, word w i, []⟩ ⟨p, word w ((i - num p) + (num p - i)), []⟩ := by
  apply Rel.lt.branch_word _ hi
  by_cases h : i < num p
  · simp only [Rel.eval, h, decide_true, ite_true, Nat.sub_eq_zero_of_le (Nat.le_of_lt h),
      Nat.zero_add]
    exact exec_rsub w i (Nat.le_of_lt h)
  · simp only [Rel.eval, h, decide_false, Bool.false_eq_true, ite_false,
      Nat.sub_eq_zero_of_le (Nat.le_of_not_gt h), Nat.add_zero]
    exact exec_sub w i (Nat.le_of_not_gt h)

/-- Natural subtraction, even on underflow. -/
def subNat : Cmd := .seq (select .le) sub

theorem exec_subNat (hi : i < 2^w) :
    Exec p q w subNat ⟨p, word w i, []⟩ ⟨p, word w (i - num p), []⟩ := by
  have h := exec_sub (p := p) (q := q) (d := p) w (max i (num p)) (Nat.le_max_right _ _)
  rw [show max i (num p) - num p = i - num p by omega] at h
  exact .seq (exec_max hi) h

/-- `k` is static; the multiplier's other operand is always read from tape. -/
theorem exec_addMultiple (w i k : Nat) :
    Exec p q w (Unary.copies add k) ⟨p, word w i, []⟩ ⟨p, word w (i + k * num p), []⟩ := by
  induction k with
  | zero => rw [Nat.zero_mul]; exact .skip (by simp [Store.cost])
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc]; exact .seq ih (exec_add w _)

theorem exec_subMultiple (w i k : Nat) :
    Exec p q w (Unary.copies sub k) ⟨p, word w (i + k * num p), []⟩ ⟨p, word w i, []⟩ := by
  induction k generalizing i with
  | zero => rw [Nat.zero_mul]; exact .skip (by simp [Store.cost])
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm (k * num p), ← Nat.add_assoc]
    have h := exec_sub (p := p) (q := q) (d := p) w (i + num p) (by omega)
    rw [Nat.add_sub_cancel] at h
    exact .seq (ih (i + num p)) h

theorem Ripple.write_states (r : Ripple) (c : Bool) :
    (Unary.machine (r.write c)).states = if c then 27 else 22 := by cases c <;> rfl

theorem Ripple.write_peak (r : Ripple) (c : Bool) (p a : List Bool) (q : Option Bool) :
    let g := Unary.machine (r.write c)
    ∃ n, Run.iter g.step (g.start p q a) n = some (g.stop .inp (r.bits c a p)) ∧
      Run.peak g.step g.cost (g.start p q a) n = a.length := by
  have h : Done p q a.length (.pre (r.write c) (.ret .inp))
      ⟨p, a, []⟩ .inp (r.bits c a p) :=
    .pre (r.write_exec c _ _ (Nat.le_refl _)) (.ret (by simp))
  obtain ⟨n, hn, le⟩ := h.compile.to_iter
  refine ⟨n, hn, Nat.le_antisymm le ?_⟩
  exact (Run.of_iter hn (cost := (Unary.machine (r.write c)).cost) (Nat.le_refl _)).start_le

private theorem peak_at_exit {cmd : Cmd} {k : Prog} {tag : Tag} {a out : List Bool}
    {s : Store} {S : Nat} (h : Exec p q S cmd ⟨p, a, []⟩ s) (he : s.cost = S)
    (done : Done p q S (.pre cmd k) ⟨p, a, []⟩ tag out) :
    let g := (Prog.pre cmd k).compile
    ∃ n, Run.iter g.step (g.start p q a) n = some (g.stop tag out) ∧
      Run.peak g.step g.cost (g.start p q a) n = S := by
  let g := (Prog.pre cmd k).compile
  have code := (Prog.pre cmd k).contains
  rw [Prog.width, Prog.emit] at code
  obtain ⟨front, back⟩ := code.split
  have exit := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right k.pos) back.fit
  have pc : label g.first 0 = g.first := by
    apply Fin.ext
    exact label_val _ (Prog.pre cmd k).pos
  have seg : Run g.step g.cost S (g.start p q a) (atPC g p q (0 + cmd.width) s) := by
    have r : Run g.step g.cost S (atPC g p q 0 ⟨p, a, []⟩) (atPC g p q (0 + cmd.width) s) :=
      h.run front exit
    simpa only [atPC, pc, Gen.start] using r
  obtain ⟨m, hm, _⟩ := seg.to_iter
  obtain ⟨n, hn, le⟩ := done.compile.to_iter
  refine ⟨n, hn, Nat.le_antisymm le ?_⟩
  have lower := Run.le_peak (cost := g.cost) (Run.iter_le_terminal hn rfl hm) hm
  exact Nat.le_trans (Nat.le_of_eq he.symm) lower

/-- The compiled program really visits the marked configuration, even if
    the selected continuation immediately discards the address. -/
theorem Rel.dispatch_peak (op : Rel) (k : Bool → Prog) (a : List Bool) {tag : Tag}
    {out : List Bool} (h : Done p q (a.length + 1) (k (op.eval (num a) (num p)))
      ⟨p, a, []⟩ tag out) :
    let g := (op.dispatch k).compile
    ∃ n, Run.iter g.step (g.start p q a) n = some (g.stop tag out) ∧
      Run.peak g.step g.cost (g.start p q a) n = a.length + 1 := by
  have mark := (op.check_iff (p := p) (q := q) (d := p) (a := a)).mpr (Nat.le_refl _)
  exact peak_at_exit mark rfl (op.dispatch_done k (Nat.le_refl _) h)

#print axioms exec_min
#print axioms exec_max
#print axioms exec_absDiff
#print axioms exec_subNat
#print axioms exec_addMultiple
#print axioms exec_subMultiple
#print axioms Ripple.write_states
#print axioms Ripple.write_peak
#print axioms Rel.dispatch_peak

end CCV.Generator.Param
