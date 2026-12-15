import CCV.Prefix.Rank

namespace CCV.Prefix

private theorem skip_head_le (x : Nat) (U : List Nat) (k : Nat) :
    top U k ≤ top (x :: U) k := by
  cases k with
  | zero => simp
  | succ k => rw [top_cons]; exact Nat.le_max_left _ _

/-- Taking both heads would conserve their sum when `c ≤ b`. If the second
head is clipped to zero, dropping it frees one more place for the tail. -/
private theorem transfer_tail {b c k : Nat} {U : List Nat}
    (grow : top (b :: U) k < c + top ((b - c) :: U) k) :
    top ((b - c) :: U) k = top U k := by
  cases k with
  | zero => simp
  | succ j =>
    have mono : top U j ≤ top U (j + 1) := top_mono U (Nat.le_succ j)
    rw [top_cons b] at grow
    rw [top_cons (b - c)] at grow ⊢
    omega

/-- A positive historical increment is attained by taking the increased
head and omitting the decreased one, with no ordering assumption on `U`. -/
theorem transfer_contact {H : Nat → Nat} {a b c i : Nat} {U : List Nat}
    (old : ∀ j, top (a :: b :: U) j ≤ H j) (hi : 1 ≤ i)
    (pos : 0 < rise H ((a + c) :: (b - c) :: U) i) :
    top ((a + c) :: (b - c) :: U) i = a + c + top U (i - 1) ∧
    rise H ((a + c) :: (b - c) :: U) i ≤ c ∧
    rank ((a + c) :: (b - c) :: U) i ≤ a + c ∧
    b - c ≤ rank ((a + c) :: (b - c) :: U) (i + 1) := by
  cases i with
  | zero => omega
  | succ k =>
    have bound := old (k + 1)
    rw [top_cons a] at bound
    obtain ⟨skip, take⟩ := Nat.max_le.mp bound
    have hit : top ((a + c) :: (b - c) :: U) (k + 1) = a + c + top U k := by
      have skip' : top ((b - c) :: U) (k + 1) ≤ H (k + 1) := by
        rw [top_cons b] at skip
        rw [top_cons]
        omega
      rw [rise, update, top_cons (a + c)] at pos
      have grow : top (b :: U) k < c + top ((b - c) :: U) k := by omega
      have tail := transfer_tail grow
      rw [top_cons]
      omega
    refine ⟨hit, ?_, ?_, ?_⟩
    · have rest := skip_head_le b U k
      rw [rise, update, hit]
      omega
    · have rest := Nat.le_trans (skip_head_le (b - c) U k) (skip_head_le (a + c) _ k)
      rw [rank, Nat.add_sub_cancel, hit]
      omega
    · rw [rank, Nat.add_sub_cancel, hit, top_cons (a + c), top_cons (b - c) U k]
      omega

-- Without clipping, all three bounds can be attained together.
example : rise (top [5, 4]) [5 + 2, 4 - 2] 1 = 2 ∧
    rank [5 + 2, 4 - 2] 1 = 7 ∧ rank [5 + 2, 4 - 2] 2 = 2 := by decide

-- Clipping can raise even the padded sums beyond the end of the list.
example : (List.range 5).map (rise (top [2, 3, 4]) [2 + 5, 3 - 5, 4]) = [0, 3, 4, 2, 2] ∧
    (List.range 5).map (rank [2 + 5, 3 - 5, 4]) = [0, 7, 4, 0, 0] := by decide

#print axioms transfer_contact

end CCV.Prefix
