import CCV.DraftCursor.Length
import CCV.DraftCursor.Allocation

namespace CCV.DraftCursor
open Replay

/-- Exact integer version of the paper's (1 + m^(2/3)) log^3(m+2). -/
def order (m : Nat) := Capacity.blocks (m*m) * (m+2).log2 ^ 3
def depthFactor := LayerCursor.depthConstant * 18^3 + 56

theorem log_le_order (m : Nat) : (m+2).log2 ≤ order m := by
  have h := Nat.pow_le_pow_right (log_pos m) (by decide : 1 ≤ 3)
  rw [Nat.pow_one] at h
  exact Nat.le_trans h (Nat.le_mul_of_pos_left _ (Capacity.blocks_pos _))

theorem delay_le (m : Nat) : delay m ≤ 26 * (m+2).log2 := by
  have hw : 0 < width m := Nat.succ_pos _
  have hh := log_lt (show width m + width m + 2 ≠ 0 by omega)
  have hs : (m*m).log2 ≤ 2 * width m := by
    by_cases he : m*m = 0
    · rw [he, show Nat.log2 0 = 0 by decide]; exact Nat.zero_le _
    have ha : m+2 < 2^width m := Nat.lt_log2_self
    apply Nat.le_of_lt
    rw [Nat.log2_lt he, Nat.two_mul, Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
  have hl : width m ≤ 2 * (m+2).log2 := width_le m
  unfold delay
  omega

theorem core_depth (m : Nat) : coreD m ≤ (LayerCursor.depthConstant * 18^3) * order m := by
  have hd : coreD m ≤ LayerCursor.depthConstant *
      (Capacity.blocks (m*m) * sizeBits (recordBits m)^3) :=
    LayerCursor.depth_le (Picks.fieldWidth m) (rows m) (m+m) (m*m)
  refine Nat.le_trans hd (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (recordBits_log m) 3))) (Nat.le_of_eq ?_))
  rw [Nat.mul_pow, order]
  ac_rfl

private theorem add_delays {l d t k a : Nat} (hl : 1 ≤ l) (ho : l ≤ t)
    (hf : a ≤ 26*l) (hd : d ≤ k*t) : a+1+d+1+a ≤ (k+56)*t := by
  rw [Nat.add_mul]
  omega

/-- Both decoders (including their internal splices), the two inter-module
    splice levels, and the comparison core. -/
theorem latency (m : Nat) : limit m ≤ depthFactor * order m :=
  add_delays (log_pos m) (log_le_order m) (delay_le m) (core_depth m)

theorem all_depth {m n j : Nat} (hj : j < (net m n).size) :
    (net m n).depth j ≤ depthFactor * order m :=
  Nat.le_trans (BooleanGraph.bounded_depth _ hj) (latency m)

#print axioms delay_le
#print axioms core_depth
#print axioms latency
#print axioms all_depth

end CCV.DraftCursor
