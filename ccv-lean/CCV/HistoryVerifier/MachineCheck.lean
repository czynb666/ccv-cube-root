import CCV.HistoryVerifier.MachineRun
import CCV.HistoryVerifier.MachineCell

namespace CCV.HistoryVerifier

variable {M : Machine} {x : List Bool} {h : Nat → Row M} {t T : Nat}

@[simp] theorem allFin_iff {n : Nat} {p : Fin n → Bool} :
    allFin p = true ↔ ∀ i, p i = true := by
  simp [allFin, List.mem_finRange]

@[simp] theorem sameSymbol_iff {n : Nat} {a b : Fin n → Bool} :
    sameSymbol a b = true ↔ a = b := by
  simp [sameSymbol, funext_iff]

@[simp] theorem sameWrite_iff {n : Nat} {a b : Option (Fin n → Bool)} :
    sameWrite a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [sameWrite]

theorem initialCheck_fields : initialCheck x h = true ↔
    (h 0).state = M.start ∧ (h 0).inputHead = 0 ∧ ∀ i, (h 0).workHead i = 0 := by
  simp [initialCheck, cell, and_assoc]

theorem stepCheck_fields : stepCheck x h t = true ↔
    (h (t+1)).state = (proposedAction x h t).state ∧
    (h (t+1)).inputHead = moveInput x.length (h t).inputHead (proposedAction x h t).inputMove ∧
    (∀ i, (h (t+1)).workHead i = moveHead ((h t).workHead i) ((proposedAction x h t).workMove i)) ∧
    ∀ i, (h t).write i = (proposedAction x h t).write i := by
  simp [stepCheck, and_assoc, forall_and]

theorem finalCheck_iff : finalCheck h T = true ↔ (h T).write = fun _ => none := by
  simp [finalCheck, funext_iff]

/-- A proof object: the checker never materializes this unbounded tape. -/
def snapshot (h : Nat → Row M) (t : Nat) : Config M :=
  ⟨(h t).state, (h t).inputHead, (h t).workHead, cell h t⟩

theorem initialCheck_iff : initialCheck x h = true ↔ snapshot h 0 = initial M := by
  rw [initialCheck_fields]
  constructor
  · rintro ⟨hq, hi, hh⟩
    exact Config.ext hq hi (funext hh) (by funext i j; rfl)
  · intro he
    exact ⟨congrArg Config.state he, congrArg Config.inputHead he,
      fun i => congrFun (congrArg Config.workHead he) i⟩

/-- A no-op and a write of the symbol already present can have the same
configuration effect. The equality of write actions is a separate condition. -/
theorem stepCheck_iff : stepCheck x h t = true ↔
    snapshot h (t+1) = step x (snapshot h t) ∧
    (h t).write = (action x (snapshot h t)).write := by
  rw [stepCheck_fields]
  constructor
  · rintro ⟨hq, hi, hh, hw⟩
    refine ⟨Config.ext hq hi (funext hh) ?_, funext hw⟩
    funext i j
    change cell h (t+1) i j = _
    rw [cell_update, hw]
    rfl
  · rintro ⟨he, hw⟩
    exact ⟨congrArg Config.state he, congrArg Config.inputHead he,
      fun i => congrFun (congrArg Config.workHead he) i, fun i => congrFun hw i⟩

theorem stepsCheck_iff {k : Nat} : stepsCheck x h t k = true ↔
    (∀ u, t ≤ u → u < t + k → stepCheck x h u = true) ∧ finalCheck h (t+k) = true := by
  induction k generalizing t with
  | zero =>
    rw [stepsCheck, Nat.add_zero]
    exact ⟨fun hf => ⟨fun u hu hlt => by omega, hf⟩, And.right⟩
  | succ k ih =>
    have hs : stepsCheck x h t (k+1) = true ↔
        stepCheck x h t = true ∧ stepsCheck x h (t+1) k = true := by
      rw [stepsCheck]; cases stepCheck x h t <;> simp
    rw [hs, ih, show t+1+k = t+(k+1) by omega]
    constructor
    · rintro ⟨first, rest, last⟩
      refine ⟨?_, last⟩
      intro u lo hi
      by_cases he : u = t
      · exact he.symm ▸ first
      · exact rest u (by omega) hi
    · rintro ⟨all, last⟩
      exact ⟨all t (Nat.le_refl _) (by omega), fun u lo => all u (by omega), last⟩

theorem check_local_iff : check x h T = true ↔
    initialCheck x h = true ∧ (∀ t, t < T → stepCheck x h t = true) ∧ finalCheck h T = true := by
  simp [check, stepsCheck_iff]

theorem check_eq_allFin (x : List Bool) (h : Nat → Row M) (T : Nat) :
    check x h T = (initialCheck x h && (allFin fun t : Fin T => stepCheck x h t.val) &&
      finalCheck h T) := by
  apply Bool.eq_iff_iff.mpr
  simp only [check_local_iff, Bool.and_eq_true, allFin_iff, and_assoc]
  exact ⟨fun ⟨a, f, z⟩ => ⟨a, fun t => f t.val t.isLt, z⟩,
    fun ⟨a, f, z⟩ => ⟨a, fun t ht => f ⟨t, ht⟩, z⟩⟩

end CCV.HistoryVerifier
