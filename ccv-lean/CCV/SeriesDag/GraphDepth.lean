import CCV.SeriesDag.GraphSize

namespace CCV.SeriesDag.Encoded
open Sharing RowLayout Series

theorem log_bound (w n m cap : Nat) :
    logD (11*n) (BooleanValue.rounds (min n cap)) ≤ 14 * Replay.sizeBits (inputs w n m) := by
  let L := inputs w n m
  let h := BooleanValue.rounds (min n cap)
  have hn : n ≤ L := record_count w n m
  have hc := blocks_bound (min n cap)
  have bound : Defect.D (11*n) h ≤ 8192 * (L+2) := by
    unfold Defect.D h BooleanValue.rounds
    omega
  let k := Replay.sizeBits L
  have hk : 0 < k := Nat.succ_pos _
  have hl : L+2 < 2^k := Nat.lt_log2_self
  change (Defect.D (11*n) h).log2 < 14*k
  apply (Nat.log2_lt (by have := Defect.D_ge_eight (11*n) h; omega)).mpr
  apply Nat.lt_of_le_of_lt bound
  apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hl (by decide : 0 < 8192))
  rw [show (8192 : Nat) = 2^13 by decide, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem mux_bound (w n m : Nat) : muxD (11*n) ≤ 32 * Replay.sizeBits (inputs w n m) := by
  let h := BooleanValue.rounds (min n 0)
  have hb : rounds (11*n) ≤ logD (11*n) h := (rounds_spec _ _).mpr
    (Nat.le_trans (show 11*n ≤ Defect.D (11*n) h by unfold Defect.D; omega) (Nat.le_of_lt Nat.lt_log2_self))
  have hr := Nat.le_trans hb (log_bound w n m 0)
  have hk : 0 < Replay.sizeBits (inputs w n m) := Nat.succ_pos _
  have hm := rounds_le (rounds (11*n))
  unfold muxD muxHeight
  omega

def depthFactor := 185 + (606000 + 1184*16^3)*14^3

theorem depth_bound (w n m cap : Nat) : depthBound w n m cap ≤
    (BooleanValue.rounds (min n cap)+1) * (depthFactor * Replay.sizeBits (inputs w n m)^3) := by
  let h := BooleanValue.rounds (min n cap)
  let k := Replay.sizeBits (inputs w n m)
  have h1 : 0 < k := Nat.succ_pos _
  have hu : k^2 ≤ k^3 := Nat.pow_le_pow_right h1 (by decide)
  have hm : k ≤ k^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right k h1
  have ha : latency w n m ≤ 153*k^2 := latency_le w n m
  have hb : muxD (11*n) ≤ 32*k := mux_bound w n m
  have hx : latency w n m + muxD (11*n) ≤ 185*k^3 := by omega
  have hy := Nat.le_trans (Dynamic.runD_cubic (11*n) h)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (log_bound w n m cap) 3)))
  rw [Nat.mul_pow, ← Nat.mul_assoc (606000 + 1184*16^3)] at hy
  change latency w n m + (Dynamic.runD (11*n) h + muxD (11*n)) ≤ (h+1)*(depthFactor*k^3)
  rw [Nat.add_comm (Dynamic.runD _ _), ← Nat.add_assoc, depthFactor, Nat.add_mul 185, Nat.mul_add (h+1)]
  exact Nat.add_le_add (Nat.le_trans hx (Nat.le_mul_of_pos_left _ (Nat.succ_pos h))) hy

/-- The bound is for the physical output gates, not an assumed depth
    bound for every internal or unreachable gate of the DAG. -/
theorem graph_depth (w n m cap : Nat) :
    depthBound w n m cap ≤ (4097 * Capacity.blocks cap) *
      (depthFactor * Replay.sizeBits (inputs w n m)^3) := by
  apply Nat.le_trans (depth_bound w n m cap)
  apply Nat.mul_le_mul_right
  have hc := Capacity.blocks_le.mpr
    (Nat.lt_of_le_of_lt (Nat.min_le_right n cap) (Capacity.blocks_spec cap).1)
  have hp := Capacity.blocks_pos cap
  unfold BooleanValue.rounds
  omega

theorem graph_depth_polylog (w n m cap : Nat) :
    let C := graph w n m cap
    let d := (4097 * Capacity.blocks cap) * (depthFactor * Replay.sizeBits (inputs w n m)^3)
    (flag w n m < C.size ∧ C.depth (flag w n m) ≤ d) ∧
      DivBus C (2*n) d (present w n m) ∧ DivBus C (2*n) d (values w n m cap) := by
  obtain ⟨hf,hp,hv⟩ := graph_outputs w n m cap
  have hd := graph_depth w n m cap
  exact ⟨⟨hf.1,Nat.le_trans hf.2 hd⟩,
    fun i hi => ⟨(hp i hi).1,Nat.le_trans (hp i hi).2 hd⟩,
    fun i hi => ⟨(hv i hi).1,Nat.le_trans (hv i hi).2 hd⟩⟩

#print axioms log_bound
#print axioms depth_bound
#print axioms graph_depth
#print axioms graph_depth_polylog

end CCV.SeriesDag.Encoded
