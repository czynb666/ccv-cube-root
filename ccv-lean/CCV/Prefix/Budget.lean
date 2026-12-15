import CCV.Prefix.Contact
import CCV.Prefix.Local
import CCV.Prefix.Sweep

namespace CCV.Prefix

variable {H : Nat → Nat} {u v M m : Nat} {xs ys cs zs : List Nat}

private theorem top_rotate (xs U : List Nat) (a i : Nat) :
    top (xs ++ a :: U) i = top ((a :: xs) ++ U) i := by
  apply top_perm
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact (List.Perm.cons x ih).trans (.swap ..)

/-- Account for each internal cut separately, retaining the other entries in
the full table at every substep. No length bound is needed until the bump. -/
theorem Sweep.advance (s : Sweep M xs cs zs) (U : List Nat) (run : Variance.Run H u v)
    (old : ∀ i, top (xs ++ U) i ≤ H i) :
    ∃ J : Nat → Nat, Variance.Run J (u + cs.length * (8*M^2)) (v + cs.length * (135*M^4)) ∧
      (∀ i, H i ≤ J i) ∧ J 1 ≤ H 1 + cs.length * (2*M) ∧ (∀ i, top (zs ++ U) i ≤ J i) := by
  induction s generalizing U with
  | single a =>
    refine ⟨H, ?_, fun _ => Nat.le_refl _, ?_, old⟩
    · simpa using run
    · simp
  | @cons a b c d bs cs ds tail hc ih =>
    obtain ⟨J, hist, le, maxJ, dom⟩ := ih (a :: U) (by
      intro i; rw [top_rotate]; exact old i)
    have now (i : Nat) : top (a :: d :: (ds ++ U)) i ≤ J i := by
      have h := dom i
      rw [top_rotate] at h
      exact h
    have width : a ≤ d + (a-b) := by have := tail.head_le; omega
    let out := (a+c) :: (d-c) :: (ds ++ U)
    have step : Variance.Step J (update J out) (8*M^2) (135*M^4) := by
      apply step_update hist.history
      intro k
      have h := transfer_energy now width c k
      exact ⟨Nat.le_trans h.1 hc.2.1, Nat.le_trans h.2 hc.2.2⟩
    refine ⟨update J out, ?_, fun i => Nat.le_trans (le i) (Nat.le_max_left _ _), ?_,
      fun _ => Nat.le_max_right _ _⟩
    · simpa only [List.length_cons, Nat.succ_mul, Nat.add_assoc] using hist.step step
    · have grow : update J out 1 ≤ J 1 + c := transfer_grow now c 1
      rw [List.length_cons, Nat.succ_mul]
      have := hc.1
      omega

/-- One paid operation. The coarse height estimate is proved before using it
to pay for the last increase. The next operation may start from `ys`, not `zs`. -/
theorem Charge.advance (pay : Charge M xs ys) (U : List Nat) (run : Variance.Run H u v)
    (old : ∀ i, top (xs ++ U) i ≤ H i) (height : H 1 ≤ 8*M*m)
    (scale : 4096*(m+1)^3 ≤ M) :
    ∃ J : Nat → Nat, Variance.Run J (u + 27*M^2) (v + 432*M^4) ∧
      (∀ i, H i ≤ J i) ∧ J 1 ≤ 8*M*(m+1) ∧ (∀ i, top (ys ++ U) i ≤ J i) := by
  obtain ⟨short, cs, zs, sweep, bound⟩ := pay
  obtain ⟨J, hist, le, maxJ, dom⟩ := sweep.advance U run old
  obtain ⟨hlen, zlen⟩ := sweep.lengths
  have few : cs.length ≤ 3 := by omega
  have small : zs.length ≤ 4 := by omega
  let out := zs.map (· + 2) ++ U
  have coarse : update J out 1 ≤ 8*M*(m+1) := by
    have grow : update J out 1 ≤ J 1 + 8 := bump_grow dom small 1
    have maxCuts := Nat.mul_le_mul_right (2*M) few
    have pos : 0 < (m+1)^3 := Nat.pow_pos (Nat.succ_pos m)
    rw [Nat.mul_succ]
    omega
  have cap : top out 1 ≤ 8*M*(m+1) := Nat.le_trans (Nat.le_max_right _ _) coarse
  have step := step_update hist.history (bump_energy dom small cap scale)
  refine ⟨update J out, (hist.step step).weaken ?_ ?_,
    fun i => Nat.le_trans (le i) (Nat.le_max_left _ _), coarse, ?_⟩
  · have := Nat.mul_le_mul_right (8*M^2) few
    omega
  · have := Nat.mul_le_mul_right (135*M^4) few
    omega
  · intro i
    exact Nat.le_trans (top_append_mono bound U i) (Nat.le_max_right _ _)

#print axioms Sweep.advance
#print axioms Charge.advance

end CCV.Prefix
