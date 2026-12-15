import CCV.HistoryVerifier.MachineCheck

namespace CCV.HistoryVerifier

variable {M : Machine} {x : List Bool} {h : Nat → Row M} {T t : Nat}

/-- The configuration reconstructed from an accepted prefix coincides with
the independent forward execution, including cells never scanned by a head. -/
theorem snapshot_correct (ok : check x h T = true) (ht : t ≤ T) :
    snapshot h t = run M x t := by
  obtain ⟨first, steps, _⟩ := check_local_iff.mp ok
  induction t with
  | zero => exact initialCheck_iff.mp first
  | succ t ih =>
    rw [(stepCheck_iff.mp (steps t ht)).1, ih (Nat.le_of_lt ht)]
    rfl

theorem cell_correct (ok : check x h T = true) (ht : t ≤ T) (i : Fin M.tapes) (j : Nat) :
    cell h t i j = (run M x t).work i j :=
  congrArg (fun c => c.work i j) (snapshot_correct ok ht)

theorem cell_bit_correct (ok : check x h T = true) (ht : t ≤ T) (i : Fin M.tapes)
    (j : Nat) (k : Fin M.width) : cell h t i j k = (run M x t).work i j k :=
  congrFun (cell_correct ok ht i j) k

theorem lastWrite_correct (ok : check x h T = true) (ht : t ≤ T) (i : Fin M.tapes) (j : Nat) :
    ((lastWrite h t i j).map Prod.snd).getD M.blank = (run M x t).work i j :=
  (cell_lastWrite h t i j).symm.trans (cell_correct ok ht i j)

theorem proposedAction_correct (ok : check x h T = true) (ht : t ≤ T) :
    proposedAction x h t = action x (run M x t) :=
  congrArg (action x) (snapshot_correct ok ht)

theorem check_sound (ok : check x h T = true) (t : Nat) (ht : t ≤ T) :
    h t = trueRow M x T t := by
  have he := snapshot_correct ok ht
  refine Row.ext (congrArg Config.state he) (congrArg Config.inputHead he)
    (congrArg Config.workHead he) ?_
  change (h t).write = if t < T then (action x (run M x t)).write else fun _ => none
  obtain ⟨_, steps, last⟩ := check_local_iff.mp ok
  by_cases lt : t < T
  · rw [ite_eq_left lt, ← he]
    exact (stepCheck_iff.mp (steps t lt)).2
  · rw [ite_eq_right lt, show t = T by omega]
    exact finalCheck_iff.mp last

/-- Completeness does not assume that a supplier also gives the full tapes.
Replaying the true *writes* suffices, by the one-cell update identity. -/
theorem cell_trueRow (M : Machine) (x : List Bool) (ht : t ≤ T) (i : Fin M.tapes) (j : Nat) :
    cell (trueRow M x T) t i j = (run M x t).work i j := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hw : (trueRow M x T t).write = (action x (run M x t)).write := by
      simp [trueRow, show t < T from ht]
    rw [cell_update, ih (Nat.le_of_lt ht), hw]
    rfl

theorem snapshot_of_trueRows (rows : ∀ u, u ≤ T → h u = trueRow M x T u) (ht : t ≤ T) :
    snapshot h t = run M x t := by
  have hr := rows t ht
  refine Config.ext (congrArg Row.state hr) (congrArg Row.inputHead hr)
    (congrArg Row.workHead hr) ?_
  funext i j
  exact (cell_congr (t := t) (fun u hu => rows u (by omega)) i j).trans (cell_trueRow M x ht i j)

theorem check_complete (rows : ∀ t, t ≤ T → h t = trueRow M x T t) : check x h T = true := by
  refine check_local_iff.mpr ⟨initialCheck_iff.mpr (snapshot_of_trueRows rows (Nat.zero_le _)),
    ?_, finalCheck_iff.mpr ?_⟩
  · intro t ht
    rw [stepCheck_iff, snapshot_of_trueRows rows (t := t+1) ht,
      snapshot_of_trueRows rows (Nat.le_of_lt ht), rows t (Nat.le_of_lt ht)]
    exact ⟨rfl, by simp [trueRow, ht]⟩
  · rw [rows T (Nat.le_refl _)]
    simp [trueRow]

theorem check_iff : check x h T = true ↔ ∀ t, t ≤ T → h t = trueRow M x T t :=
  ⟨check_sound, check_complete⟩

theorem check_congr {g : Nat → Row M} (he : ∀ t, t ≤ T → h t = g t) (x : List Bool) :
    check x h T = check x g T := by
  apply Bool.eq_iff_iff.mpr
  rw [check_iff, check_iff]
  exact ⟨fun f t ht => (he t ht).symm.trans (f t ht), fun f t ht => (he t ht).trans (f t ht)⟩

theorem check_zero_iff : check x h 0 = true ↔
    h 0 = ⟨M.start, 0, fun _ => 0, fun _ => none⟩ := by
  simp [check_iff, trueRow, run, initial]

theorem checked_heads (ok : check x h T = true) (ht : t ≤ T) :
    (h t).inputHead ≤ x.length + 1 ∧ (h t).inputHead ≤ t ∧ ∀ i, (h t).workHead i ≤ t := by
  rw [check_sound ok t ht]
  have hi := run_inputHead_le M x t
  exact ⟨hi.1, hi.2, run_workHead_le M x t⟩

theorem checked_halted {u : Nat} (ok : check x h T = true) (stop : M.halt (h t).state = true)
    (hu : t ≤ u) (hT : u ≤ T) : h u = h t ∧ (h u).write = fun _ => none := by
  have ht := Nat.le_trans hu hT
  rw [check_sound ok t ht] at stop
  change M.halt (run M x t).state = true at stop
  rw [check_sound ok u hT, check_sound ok t ht, trueRow_frozen stop hu,
    trueRow_frozen stop (Nat.le_refl _)]
  exact ⟨rfl, rfl⟩

#print axioms run_initial
#print axioms readInput_bit
#print axioms step_active
#print axioms step_heads
#print axioms step_writes
#print axioms step_keeps
#print axioms run_frozen
#print axioms run_work_blank
#print axioms lastWrite_none_iff
#print axioms lastWrite_some_iff
#print axioms cell_lastWrite
#print axioms lastWrite_correct
#print axioms proposedAction_correct
#print axioms initialCheck_iff
#print axioms stepCheck_iff
#print axioms check_eq_allFin
#print axioms check_iff
#print axioms check_zero_iff
#print axioms checked_heads
#print axioms checked_halted
#print axioms cell_correct
#print axioms cell_bit_correct

end CCV.HistoryVerifier
