import CCV.MixedTensor.Tensor
import CCV.MixedTensor.Blocks

namespace CCV.MixedTensor

open CCV.Spin CCV.Spin.Coordinates CCV.Slots.Mix CCV.MixedSeries CCV.Lift

variable {k L P i t c j l : Nat} {hn : 3 ≤ k+1} {r : Rat}
    {nodes : List (Node (k+1))} {y : Nat → Data k} {q : Node (k+1)}

private theorem parent_support {a : Nat} {f : Mat (k+1) → Rat}
    (h : parent P t a f j ≠ 0) : start P k t a ≤ j ∧ j < start P k t a + (k+1) := by
  by_cases h' : start P k t a ≤ j ∧ j < start P k t a + (k+1)
  · exact h'
  · exact False.elim (h (ite_eq_right h'))

/-- Nonzero linear coefficients are confined to a referenced, same-order block. -/
theorem linear_support (h : (coefficients hn r y P t i c (some q)).A j ≠ 0) :
    ∃ a ∈ q.refs, start P k t a ≤ j ∧ j < start P k t a + (k+1) := by
  cases q with
  | src o => cases o <;> exact False.elim (h rfl)
  | un o a =>
    refine ⟨a, by simp [Row.refs], ?_⟩
    cases o <;> simp only [coefficients] at h <;> exact parent_support h
  | bin o a b =>
    simp only [coefficients] at h
    by_cases ha : parent P t a (fun H => coord (bin hn o H (scalar 0)) c) j = 0
    · rw [ha, Rat.zero_add] at h
      exact ⟨b, by simp [Row.refs], parent_support h⟩
    · exact ⟨a, by simp [Row.refs], parent_support ha⟩

/-- Only an inverse has quadratic support; the first leg is its parent and
    the second leg is its own row at a strictly smaller order. -/
theorem quadratic_support (h : (coefficients hn r y P t i c (some q)).Q j l ≠ 0) :
    ∃ a d, q = .un .inv a ∧ d < t ∧
      (start P k (t-d-1) a ≤ j ∧ j < start P k (t-d-1) a + (k+1)) ∧
      (start P k d i ≤ l ∧ l < start P k d i + (k+1)) := by
  cases q with
  | src o => cases o <;> exact False.elim (h rfl)
  | bin => exact False.elim (h rfl)
  | un o a =>
    cases o with
    | lin => exact False.elim (h rfl)
    | inv =>
      simp only [coefficients, convolution] at h
      obtain ⟨d, hd, hj, hl⟩ := pairs_support h
      exact ⟨a, d, rfl, hd, hj, hl⟩

theorem ordered (htop : Topo nodes) (hP : 0 < P) :
    Ordered (P*(k+1)) (L*(P*(k+1))) (system hn r nodes y P) := by
  refine ⟨Nat.mul_pos hP (Nat.succ_pos k), ?_, ?_⟩
  · intro p hp j _ h
    obtain ⟨t, i, c, _, hi, hc, rfl⟩ := address_cases hP hp
    change (slice (system hn r nodes y P) (start P k t i + c)).A j ≠ 0 at h
    rw [system_at hi hc] at h
    cases hq : nodes[i]? with
    | none => rw [hq] at h; exact False.elim (h rfl)
    | some q =>
      rw [hq] at h
      obtain ⟨a, ha, _, hj⟩ := linear_support h
      have he := start_before (htop i q hq a ha) P k t
      exact Nat.lt_of_lt_of_le hj (Nat.le_trans he (Nat.le_add_right _ c))
  · intro p hp j _ l _ h
    obtain ⟨t, i, c, _, hi, hc, rfl⟩ := address_cases hP hp
    change (slice (system hn r nodes y P) (start P k t i + c)).Q j l ≠ 0 at h
    rw [system_at hi hc] at h
    cases hq : nodes[i]? with
    | none => rw [hq] at h; exact False.elim (h rfl)
    | some q =>
      rw [hq] at h
      obtain ⟨a, d, rfl, hd, hj, hl⟩ := quadratic_support h
      have ha := Nat.lt_trans (htop i _ hq a (by simp [Row.refs])) hi
      rw [block_level ha hj, block_level hi hl, address_level hi hc]
      omega

#print axioms linear_support
#print axioms quadratic_support
#print axioms ordered

end CCV.MixedTensor
