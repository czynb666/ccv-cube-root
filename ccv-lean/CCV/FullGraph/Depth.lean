import CCV.FullGraph.Circuit
import CCV.MixedRoots.Request

namespace CCV.FullGraph
open Replay (sizeBits)
open MixedRoots (scale)
open MixedInput (inputs)

def order (m P N : Nat) := Capacity.blocks P * sizeBits (scale m P N)^4

def Depth (c d : Nat) := ∀ m P k, limit c m P k ≤ d * order m P (k+1)

private theorem expanded (c m P k : Nat) : limit c m P k =
    MixedGraph.limit m P k + MixedSchedule.stages P * latency c m P k := by
  simp only [limit,duration,delay,MixedGraph.limit,MixedGraph.delay,MixedBridge.roundsD,Nat.mul_add]
  omega

theorem depth (c : Nat) : ∃ d, Depth c d := by
  obtain ⟨v,hv⟩ := MixedGraph.graph_depth
  refine ⟨v+4096*c,?_⟩
  intro m P k
  let L := scale m P (k+1)
  have hl : inputs m P (k+1) ≤ L := Nat.le_max_right ..
  have h := hv m P k L (by unfold L scale; omega) (by unfold L scale; omega) hl
  have ht : sizeBits (inputs m P (k+1)) ≤ sizeBits L :=
    (Nat.log2_lt (by omega : inputs m P (k+1)+2 ≠ 0)).mpr
      (Nat.lt_of_le_of_lt (Nat.add_le_add_right hl 2) Nat.lt_log2_self)
  have hr := Nat.le_trans (Nat.pow_le_pow_left ht 3)
    (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 3 ≤ 4))
  rw [expanded, Nat.add_mul, order,Nat.mul_left_comm v, MixedSchedule.stages,latency,
    Nat.mul_mul_mul_comm 4096]
  exact Nat.add_le_add h (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr))

/-- Ordinary depth budget, independent of which gates are reachable. -/
def net {k : Nat} (hn : 3 ≤ k+1) (e d m P : Nat) :=
  BooleanGraph.bounded (graph hn e m P) (d * order m P (k+1))

def pins {k : Nat} (hn : 3 ≤ k+1) (e d m P : Nat) :=
  MixedGraph.rewire (outputs hn e m P) (BooleanGraph.pin (graph hn e m P) (d * order m P (k+1)))

theorem log_le (m P N : Nat) : sizeBits (scale m P N) ≤ order m P N := by
  have h := Nat.pow_le_pow_right (show 0 < sizeBits (scale m P N) from Nat.succ_pos _)
    (by decide : 1 ≤ 4)
  rw [Nat.pow_one] at h
  exact Nat.le_trans h (Nat.le_mul_of_pos_left _ (Capacity.blocks_pos P))

#print axioms depth
#print axioms log_le

end CCV.FullGraph
