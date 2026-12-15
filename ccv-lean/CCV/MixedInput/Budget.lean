import CCV.MixedInput.Sheet

namespace CCV.MixedInput
open Sharing Replay Encoding.Extra.Mixed

theorem tape_bound (m n N : Nat) : (N+5)*n ≤ inputs m n N := by
  have hp : 0 < size m n N := Nat.succ_pos _
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ hp) (Nat.le_add_left _ _)

theorem n_le (m n N : Nat) : n ≤ inputs m n N :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (tape_bound m n N)

private theorem scale_le (m N : Nat) {n : Nat} (hn : n ≠ 0) :
    15 + m + 2*n + N ≤ 8 * (inputs m n N + 2) := by
  have : N+5 ≤ inputs m n N := Nat.le_trans
    (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)) (tape_bound m n N)
  have := n_le m n N
  have : m ≤ inputs m n N := Nat.le_add_right _ _
  omega

theorem rounds_le (m n N : Nat) : rounds m n N ≤ sizeBits (inputs m n N) + 3 := by
  rw [rounds]
  split
  · exact Nat.zero_le _
  next hn =>
    have hs := scale_le m N hn
    have hp : inputs m n N + 2 < 2 ^ sizeBits (inputs m n N) := Nat.lt_log2_self
    change (15 + m + 2*n + N).log2 < _
    rw [Nat.log2_lt (by omega), Nat.pow_add]
    omega

theorem height_le (m n N : Nat) : height m n N + 1 ≤ 64 * (rounds m n N + 4) := by
  by_cases hn : n = 0 <;> simp only [height, rounds, hn, ite_true, ite_false, wide] <;> omega

theorem latency_le (m n N : Nat) : latency m n N ≤ 1152 * sizeBits (inputs m n N)^2 := by
  let w := sizeBits (inputs m n N)
  have hw : 2 ≤ w := by
    have hp : inputs m n N + 2 < 2^w := Nat.lt_log2_self
    apply Nat.le_of_not_lt
    intro h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show w ≤ 1 by omega)
    omega
  have hr : rounds m n N ≤ w+3 := rounds_le m n N
  have ha : steps m n N ≤ 4*w := by unfold steps; omega
  have hb : height m n N + 1 ≤ 288*w := by have := height_le m n N; omega
  refine Nat.le_trans (Nat.mul_le_mul ha hb) (Nat.le_of_eq ?_)
  change 4*w*(288*w) = 1152*w^2
  rw [Nat.mul_mul_mul_comm, Nat.pow_two]

private theorem slots_le (m n N : Nat) :
    slots (height m n N) ≤ (256 * (inputs m n N+2))^64 := by
  have hb : 2^(rounds m n N+4) ≤ 256 * (inputs m n N+2) := by
    rw [Nat.pow_add, rounds]
    split
    · omega
    next hn =>
      have := scale_le m N hn
      have := (size_bounds m n N).2
      omega
  refine Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans ?_ (Nat.pow_le_pow_left hb 64))
  rw [← Nat.pow_mul, Nat.mul_comm _ 64]
  exact Nat.pow_le_pow_right (by decide) (height_le _ _ _)

theorem budget_le (m n N : Nat) :
    inputs m n N + cost m n N ≤ (256 * (inputs m n N + 2)) ^ 68 := by
  let L := inputs m n N
  let U := 256 * (L+2)
  have hn : n ≤ L := n_le m n N
  have hw : sizeBits L ≤ L+2 := (Nat.log2_lt (by omega : L+2 ≠ 0)).mpr Nat.lt_two_pow_self
  have ht : steps m n N ≤ U := by
    have : rounds m n N ≤ sizeBits L + 3 := rounds_le m n N
    unfold steps U
    omega
  have hb : bands n ≤ U := by unfold bands U; omega
  have hp : pitch n ≤ U := by unfold pitch U; omega
  have hc : cost m n N ≤ U^67 := by
    refine Nat.le_trans (Nat.mul_le_mul ht (Nat.mul_le_mul (Nat.mul_le_mul hb hp)
      (slots_le m n N))) (Nat.le_of_eq ?_)
    change U * (U * U * U^64) = U^67
    rw [← Nat.pow_two, ← Nat.pow_add, Nat.mul_comm, ← Nat.pow_succ]
  have hu : 2 ≤ U := by unfold U; omega
  have hx : L ≤ U^67 := by
    have : L ≤ U^1 := by rw [Nat.pow_one]; unfold U; omega
    exact Nat.le_trans this (Nat.pow_le_pow_right (by omega) (by decide))
  refine Nat.le_trans (Nat.add_le_add hx hc) ?_
  change U^67 + U^67 ≤ U^68
  rw [← Nat.mul_two, Nat.pow_succ U 67]
  exact Nat.mul_le_mul_left _ hu

set_option exponentiation.threshold 640 in
theorem budget_poly (m n N : Nat) : inputs m n N + cost m n N ≤ (inputs m n N + 2)^612 := by
  let L := inputs m n N
  have h : 256 ≤ (L+2)^8 := Nat.pow_le_pow_left (by omega : 2 ≤ L+2) 8
  have e : 256 * (L+2) ≤ (L+2)^9 := by rw [Nat.pow_succ _ 8]; exact Nat.mul_le_mul_right _ h
  refine Nat.le_trans (budget_le _ _ _) ?_
  exact Nat.le_trans (Nat.pow_le_pow_left e 68) (Nat.le_of_eq (Nat.pow_mul (L+2) 9 68).symm)

/-- Conversion to an external record/atom budget. A common parameter P
    must also cover the explicitly materialized external assignment. -/
theorem input_scale {m n N P : Nat} (hm : m ≤ P) (hn : n ≤ P) (ha : N ≤ P) :
    inputs m n N + 2 ≤ (8*(P+2))^4 ∧ sizeBits (inputs m n N) ≤ 4*(sizeBits P+3) := by
  let U := 8*(P+2)
  have hu : 2 ≤ U := by unfold U; omega
  have hw : size m n N ≤ 15 + m + 2*n + N :=
    (Nat.log2_lt (by omega : 15 + m + 2*n + N ≠ 0)).mpr Nat.lt_two_pow_self
  have h1 : size m n N ≤ U := by unfold U; omega
  have h2 : N+5 ≤ U := by unfold U; omega
  have h3 : n ≤ U := by unfold U; omega
  have h4 : m+2 ≤ U := by unfold U; omega
  have hc : size m n N * ((N+5)*n) ≤ U^3 := by
    rw [Nat.pow_succ _ 2, Nat.pow_two, Nat.mul_assoc]
    exact Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
  have hs : m+2 ≤ U^3 := Nat.le_trans h4 (by
    simpa using Nat.pow_le_pow_right (by omega : 0 < U) (by decide : 1 ≤ 3))
  have hl : inputs m n N + 2 ≤ U^4 := by
    rw [inputs, Nat.add_right_comm, Nat.pow_succ U 3]
    refine Nat.le_trans (Nat.add_le_add hs hc) ?_
    rw [← Nat.mul_two]
    exact Nat.mul_le_mul_left _ hu
  have hp : U < 2^(sizeBits P+3) := by
    have : P+2 < 2^sizeBits P := Nat.lt_log2_self
    rw [Nat.pow_add]
    unfold U
    omega
  refine ⟨hl, ?_⟩
  change (inputs m n N + 2).log2 < _
  rw [Nat.log2_lt (by omega), Nat.mul_comm 4, Nat.pow_mul]
  exact Nat.lt_of_le_of_lt hl (Nat.pow_lt_pow_left hp (by decide))

#print axioms latency_le
#print axioms budget_le
#print axioms budget_poly
#print axioms input_scale

end CCV.MixedInput
