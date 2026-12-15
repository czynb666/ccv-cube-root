import CCV.HistoryVerifier.MachineDefs

namespace CCV.HistoryVerifier

variable {M : Machine} {x : List Bool} {t u T : Nat}

theorem Config.ext {c d : Config M} (hs : c.state = d.state)
    (hx : c.inputHead = d.inputHead) (hh : c.workHead = d.workHead) (hw : c.work = d.work) :
    c = d := by
  cases c; cases d; simp_all

theorem Row.ext {r s : Row M} (hq : r.state = s.state)
    (hx : r.inputHead = s.inputHead) (hh : r.workHead = s.workHead) (hw : r.write = s.write) :
    r = s := by
  cases r; cases s; simp_all

@[simp] theorem readInput_left (x : List Bool) : readInput x 0 = .left := rfl

@[simp] theorem readInput_right (x : List Bool) : readInput x (x.length + 1) = .right := by
  simp [readInput]

theorem readInput_bit (x : List Bool) (j : Nat) (hj : j < x.length) :
    readInput x (j + 1) = .bit x[j] := by
  simp [readInput, hj]

theorem run_initial (M : Machine) (x : List Bool) :
    (run M x 0).state = M.start ∧ (run M x 0).inputHead = 0 ∧
    (∀ i, (run M x 0).workHead i = 0) ∧ (∀ i j, (run M x 0).work i j = M.blank) ∧
    readInput x 0 = .left ∧ readInput x (x.length + 1) = .right :=
  ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl, rfl, readInput_right x⟩

theorem step_active {c : Config M} (x : List Bool) (live : M.halt c.state = false) :
    action x c = M.delta c.state (readInput x c.inputHead) (fun i => c.work i (c.workHead i)) := by
  simp [action, transition, live]

theorem step_heads (x : List Bool) (c : Config M) :
    (step x c).state = (action x c).state ∧
    (step x c).inputHead = moveInput x.length c.inputHead (action x c).inputMove ∧
    ∀ i, (step x c).workHead i = moveHead (c.workHead i) ((action x c).workMove i) :=
  ⟨rfl, rfl, fun _ => rfl⟩

theorem step_writes {c : Config M} {i : Fin M.tapes} {b : Symbol M}
    (hw : (action x c).write i = some b) : (step x c).work i (c.workHead i) = b := by
  simp [step, hw]

theorem step_keeps {c : Config M} {i : Fin M.tapes} {j : Nat}
    (hw : j ≠ c.workHead i ∨ (action x c).write i = none) :
    (step x c).work i j = c.work i j := by
  rcases hw with h | h <;> simp [step, h]

theorem step_halted {c : Config M} (x : List Bool) (stop : M.halt c.state = true) :
    step x c = c ∧ (action x c).write = fun _ => none := by
  constructor
  · apply Config.ext <;> simp [step, action, transition, stop, moveInput, moveHead]
  · simp [action, transition, stop]

theorem run_frozen (stop : M.halt (run M x t).state = true) (hu : t ≤ u) :
    run M x u = run M x t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hu
  clear hu
  induction d with
  | zero => rfl
  | succ d ih => rw [← Nat.add_assoc, run, ih, (step_halted x stop).1]

theorem trueRow_frozen (stop : M.halt (run M x t).state = true) (hu : t ≤ u) (T : Nat) :
    trueRow M x T u = ⟨(run M x t).state, (run M x t).inputHead,
      (run M x t).workHead, fun _ => none⟩ := by
  simp [trueRow, run_frozen stop hu, (step_halted x stop).2]

theorem moveHead_le (j : Nat) (d : Move) : moveHead j d ≤ j + 1 := by
  cases d <;> simp only [moveHead] <;> omega

theorem moveInput_le {n j : Nat} (hj : j ≤ n + 1) (d : Move) :
    moveInput n j d ≤ n + 1 ∧ moveInput n j d ≤ j + 1 := by
  cases d with
  | left => exact ⟨Nat.le_trans (Nat.sub_le _ _) hj, Nat.le_trans (Nat.sub_le _ _) (Nat.le_succ _)⟩
  | stay => exact ⟨hj, Nat.le_succ _⟩
  | right =>
    rw [moveInput]
    by_cases h : j < n + 1
    · rw [ite_eq_left h]; exact ⟨h, Nat.le_refl _⟩
    · rw [ite_eq_right h]; exact ⟨hj, Nat.le_succ _⟩

theorem run_inputHead_le (M : Machine) (x : List Bool) (t : Nat) :
    (run M x t).inputHead ≤ x.length + 1 ∧ (run M x t).inputHead ≤ t := by
  induction t with
  | zero => simp [run, initial]
  | succ t ih =>
    have hm := moveInput_le ih.1 (action x (run M x t)).inputMove
    exact ⟨hm.1, Nat.le_trans hm.2 (Nat.succ_le_succ ih.2)⟩

theorem run_workHead_le (M : Machine) (x : List Bool) (t : Nat) (i : Fin M.tapes) :
    (run M x t).workHead i ≤ t := by
  induction t with
  | zero => exact Nat.le_refl 0
  | succ t ih =>
    exact Nat.le_trans (moveHead_le _ ((action x (run M x t)).workMove i)) (Nat.succ_le_succ ih)

/-- At time `t` only positions strictly below `t` can have been written. -/
theorem run_work_blank (M : Machine) (x : List Bool) (i : Fin M.tapes) {j : Nat} (hj : t ≤ j) :
    (run M x t).work i j = M.blank := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have he : j ≠ (run M x t).workHead i := by have := run_workHead_le M x t i; omega
    rw [run, step_keeps (.inl he), ih (by omega)]

end CCV.HistoryVerifier
