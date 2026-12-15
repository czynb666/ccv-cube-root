import CCV.HistoryVerifier.MachineDefs

namespace CCV.HistoryVerifier

variable {M : Machine} {h : Nat → Row M} {s t j : Nat} {i : Fin M.tapes} {b : Symbol M}

theorem writeAt_some_iff {r : Row M} :
    writeAt r i j = some b ↔ j = r.workHead i ∧ r.write i = some b := by
  by_cases he : j = r.workHead i <;> simp [writeAt, he]

theorem writeAt_none_iff {r : Row M} :
    writeAt r i j = none ↔ j ≠ r.workHead i ∨ r.write i = none := by
  by_cases he : j = r.workHead i <;> simp [writeAt, he]

/-- The same decreasing scan as `cell`, retaining also the time of the hit. -/
def lastWrite (h : Nat → Row M) : Nat → Fin M.tapes → Nat → Option (Nat × Symbol M)
  | 0, _, _ => none
  | t + 1, i, j => match writeAt (h t) i j with
    | some b => some (t, b)
    | none => lastWrite h t i j

theorem lastWrite_none_iff : lastWrite h t i j = none ↔
    ∀ s, s < t → writeAt (h s) i j = none := by
  induction t with
  | zero => simp [lastWrite]
  | succ t ih =>
    rw [lastWrite]
    cases hw : writeAt (h t) i j with
    | none =>
      change lastWrite h t i j = none ↔ _
      rw [ih]
      constructor
      · intro old s hs
        by_cases he : s = t
        · exact he.symm ▸ hw
        · exact old s (by omega)
      · exact fun all s hs => all s (by omega)
    | some a =>
      constructor
      · intro hf; contradiction
      · intro all; exact (by simpa [hw] using all t (Nat.lt_succ_self t) : False).elim

theorem lastWrite_some_iff : lastWrite h t i j = some (s, b) ↔
    s < t ∧ writeAt (h s) i j = some b ∧
      ∀ u, s < u → u < t → writeAt (h u) i j = none := by
  induction t with
  | zero => simp [lastWrite]
  | succ t ih =>
    rw [lastWrite]
    cases hw : writeAt (h t) i j with
    | none =>
      change lastWrite h t i j = some (s, b) ↔ _
      rw [ih]
      constructor
      · rintro ⟨hs, hit, old⟩
        refine ⟨by omega, hit, ?_⟩
        intro u hsu hu
        by_cases he : u = t
        · exact he.symm ▸ hw
        · exact old u hsu (by omega)
      · rintro ⟨hs, hit, old⟩
        have ne : s ≠ t := by rintro rfl; simp [hw] at hit
        exact ⟨by omega, hit, fun u hsu hu => old u hsu (by omega)⟩
    | some a =>
      change some (t, a) = some (s, b) ↔ _
      constructor
      · intro e
        cases e
        exact ⟨Nat.lt_succ_self _, hw, fun u hsu hu => by omega⟩
      · rintro ⟨hs, hit, old⟩
        have ns : ¬s < t := by
          intro lt
          have := old t lt (Nat.lt_succ_self _)
          simp [hw] at this
        have he : s = t := by omega
        subst s
        rw [hw] at hit
        rw [Option.some.inj hit]

theorem cell_lastWrite (h : Nat → Row M) (t : Nat) (i : Fin M.tapes) (j : Nat) :
    cell h t i j = ((lastWrite h t i j).map Prod.snd).getD M.blank := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [cell, lastWrite]
    cases writeAt (h t) i j with
    | none => exact ih
    | some _ => rfl

theorem cell_blank (hw : ∀ s, s < t → writeAt (h s) i j = none) :
    cell h t i j = M.blank := by
  rw [cell_lastWrite, lastWrite_none_iff.mpr hw]; rfl

theorem cell_of_latest (hs : s < t) (hit : writeAt (h s) i j = some b)
    (latest : ∀ u, s < u → u < t → writeAt (h u) i j = none) : cell h t i j = b := by
  rw [cell_lastWrite, lastWrite_some_iff.mpr ⟨hs, hit, latest⟩]; rfl

theorem cell_update (h : Nat → Row M) (t : Nat) (i : Fin M.tapes) (j : Nat) :
    cell h (t+1) i j = if j = (h t).workHead i then
      ((h t).write i).getD (cell h t i j) else cell h t i j := by
  rw [cell, writeAt]
  by_cases he : j = (h t).workHead i
  · rw [ite_eq_left he, ite_eq_left he]; cases (h t).write i <;> rfl
  · rw [ite_eq_right he, ite_eq_right he]

/-- The scan does not consult the current row or any later row. -/
theorem cell_congr {h' : Nat → Row M} (he : ∀ s, s < t → h s = h' s)
    (i : Fin M.tapes) (j : Nat) : cell h t i j = cell h' t i j := by
  induction t with
  | zero => rfl
  | succ t ih => rw [cell, cell, he t (Nat.lt_succ_self _), ih (fun s hs => he s (by omega))]

end CCV.HistoryVerifier
