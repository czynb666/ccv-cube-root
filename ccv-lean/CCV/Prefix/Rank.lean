import CCV.Prefix.Basic

namespace CCV.Prefix

theorem top_mono (xs : List Nat) {i j : Nat} (h : i ≤ j) : top xs i ≤ top xs j := by
  induction xs generalizing i j with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        rw [top_cons, top_cons]
        exact Nat.max_le.mpr ⟨Nat.le_trans (ih h) (Nat.le_max_left _ _),
          Nat.le_trans (Nat.add_le_add_left (ih (Nat.le_of_succ_le_succ h)) x)
            (Nat.le_max_right _ _)⟩

theorem top_eq_sum (xs : List Nat) {i : Nat} (hi : xs.length ≤ i) : top xs i = xs.sum := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons] at hi
    cases i with
    | zero => omega
    | succ i =>
      rw [top_cons, ih (i := i + 1) (by omega), ih (i := i) (by omega), List.sum_cons]
      omega

theorem rank_eq_zero_of_length_lt (xs : List Nat) {i : Nat} (hi : xs.length < i) :
    rank xs i = 0 := by
  rw [rank, top_eq_sum xs (Nat.le_of_lt hi), top_eq_sum xs (i := i - 1) (by omega), Nat.sub_self]

theorem top_add_rank_succ (xs : List Nat) (i : Nat) :
    top xs i + rank xs (i + 1) = top xs (i + 1) :=
  Nat.add_sub_of_le (top_mono xs (Nat.le_succ i))

/-- The two adjacent concavity inequalities on the tail also control the
mixed choices of taking the head at only one of the two outer indices. -/
theorem top_concave (xs : List Nat) (i : Nat) :
    top xs (i + 2) + top xs i ≤ top xs (i + 1) + top xs (i + 1) := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero =>
      have h := ih 0
      rw [top_cons, top_zero, top_cons]
      simp only [Nat.reduceAdd, top_zero] at h ⊢
      omega
    | succ i =>
      have h₁ := ih i
      have h₂ := ih (i + 1)
      rw [top_cons, top_cons, top_cons]
      simp only [Nat.add_assoc, Nat.reduceAdd] at h₂ ⊢
      omega

theorem rank_anti (xs : List Nat) {i : Nat} (hi : 1 ≤ i) : rank xs (i + 1) ≤ rank xs i := by
  cases i with
  | zero => omega
  | succ i =>
    have h := top_concave xs i
    have hm := top_mono xs (Nat.le_succ i)
    change top xs (i + 2) - top xs (i + 1) ≤ top xs (i + 1) - top xs i
    omega

theorem rank_anti_of_le (xs : List Nat) {i j : Nat} (hi : 1 ≤ i) (h : i ≤ j) :
    rank xs j ≤ rank xs i := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans (rank_anti xs (Nat.le_trans hi h)) ih

theorem mul_rank_le (xs : List Nat) (i : Nat) : i * rank xs i ≤ top xs i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : i * rank xs (i + 1) ≤ top xs i := by
      cases i with
      | zero => simp
      | succ i => exact Nat.le_trans (Nat.mul_le_mul_left _ (rank_anti xs (Nat.succ_pos i))) ih
    rw [Nat.succ_mul, ← top_add_rank_succ xs i]
    exact Nat.add_le_add_right h _

theorem top_le_mul (xs : List Nat) (i : Nat) : top xs i ≤ i * top xs 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← top_add_rank_succ xs i, Nat.succ_mul]
    apply Nat.add_le_add ih
    simpa [rank] using rank_anti_of_le xs (Nat.le_refl 1) (Nat.succ_pos i)

theorem le_top_one {x : Nat} {xs : List Nat} (hx : x ∈ xs) : x ≤ top xs 1 := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [top_cons, top_zero, Nat.add_zero]
    rcases List.mem_cons.mp hx with rfl | h
    · exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_left _ _)

example :
    (List.range 6).map (top [2, 0, 5, 5]) = [0, 5, 10, 12, 12, 12] ∧
    (List.range 6).map (rank [2, 0, 5, 5]) = [0, 5, 5, 2, 0, 0] := by decide

#print axioms top_mono
#print axioms top_eq_sum
#print axioms rank_eq_zero_of_length_lt
#print axioms top_add_rank_succ
#print axioms top_concave
#print axioms rank_anti
#print axioms rank_anti_of_le
#print axioms mul_rank_le
#print axioms top_le_mul
#print axioms le_top_one

end CCV.Prefix
