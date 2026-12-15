import CCV.DraftCursor.Core

namespace CCV.DraftCursor
open Replay Picks

/-- The load tape is charged in addition to the load records themselves. -/
def recordBits (m : Nat) := descLen m + (m+m)

theorem log_pos (m : Nat) : 1 ≤ (m+2).log2 :=
  (Nat.le_log2 (by omega)).mpr (by change 2 ≤ m+2; omega)

theorem log_lt {x : Nat} (h : x ≠ 0) : x.log2 < x :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.log2_self_le h)

theorem width_le (m : Nat) : sizeBits m ≤ 2 * (m+2).log2 := by
  have := log_pos m
  unfold sizeBits
  omega

theorem ranking_size {m n : Nat} (hn : 0 < n) (hnm : n ≤ m) :
    m ≤ rankLen m n ∧ rankLen m n ≤ 2 * (m*m) * (m+2).log2 := by
  constructor
  · exact Nat.le_trans (Nat.le_mul_of_pos_left m hn)
      (Nat.le_mul_of_pos_right _ (show 0 < width m from Nat.succ_pos _))
  · refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right m hnm) (width_le m)) ?_
    exact Nat.le_of_eq (by ac_rfl)

theorem recordBits_bound (m : Nat) :
    m*m ≤ recordBits m ∧ recordBits m ≤ 41 * (m*m) * (m+2).log2 := by
  have hs : m ≤ m*m := by
    cases m with
    | zero => exact Nat.le_refl 0
    | succ m => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hlo := Nat.le_trans (Nat.le_add_left (m*m) (m+m))
    (SeriesDag.Encoded.record_count (fieldWidth m) (rows m) (m+m))
  have hl := log_pos m
  have ht : Encoding.stride (fieldWidth m) ≤ 13 * (m+2).log2 := by
    unfold Encoding.stride fieldWidth
    omega
  have hx : descLen m ≤ 3*(m*m)*(13*(m+2).log2) :=
    Nat.mul_le_mul (by unfold rows; omega) ht
  rw [← Nat.mul_assoc, Nat.mul_right_comm 3 (m*m) 13, Nat.mul_assoc] at hx
  have hh := Nat.le_mul_of_pos_right (m*m) hl
  refine ⟨hlo,?_⟩
  rw [recordBits, Nat.mul_assoc]
  omega

theorem records_length {m : Nat} (r : Fin m → Ranking m) : (records r).length = recordBits m := by
  rw [records, List.length_append, desc_length, loads, tapeOf_length]; rfl

theorem recordBits_poly (m : Nat) : recordBits m + 2 ≤ (m+2)^9 := by
  have hl : (m*m)*(m+2).log2 ≤ (m+2)^3 := by
    rw [Nat.pow_succ, Nat.pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
      (Nat.le_of_lt (log_lt (by omega)))
  have hh := (recordBits_bound m).2
  rw [Nat.mul_assoc] at hh
  have hp : 0 < (m+2)^3 := Nat.pow_pos (by omega)
  rw [show 9 = 6+3 from rfl, Nat.pow_add]
  refine Nat.le_trans (show recordBits m + 2 ≤ 64*(m+2)^3 by omega) ?_
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 2 ≤ m+2) 6)

theorem recordBits_log (m : Nat) : sizeBits (recordBits m) ≤ 18 * (m+2).log2 := by
  have h : sizeBits (recordBits m) ≤ 9 * sizeBits m := by
    change (recordBits m + 2).log2 < _
    apply (Nat.log2_lt (by omega)).mpr
    rw [Nat.mul_comm 9, Nat.pow_mul]
    exact Nat.lt_of_le_of_lt (recordBits_poly m) (Nat.pow_lt_pow_left
      (show m+2 < 2^sizeBits m from Nat.lt_log2_self) (by decide))
  have := width_le m
  omega

#print axioms ranking_size
#print axioms recordBits_bound
#print axioms recordBits_log

end CCV.DraftCursor
