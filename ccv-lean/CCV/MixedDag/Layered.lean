import CCV.MixedDag.Graph
import CCV.BooleanGraph

namespace CCV.MixedDag
open Sharing Series MixedSeries

/-- Optional stand-alone form. Copying lanes to successive layers also
    bounds gates outside the output cones, without a reachability test. -/
def layered (m n H : Nat) := BooleanGraph.bounded (graph m n H) (solveD n H)

def layeredOut (m n H : Nat) : Lines := fun i j =>
  BooleanGraph.pin (graph m n H) (solveD n H) (outputs m n H i j)

variable {m n H i : Nat} {F : System Int}

theorem layered_depth (hi : i < (layered m n H).size) :
    (layered m n H).depth i ≤ depthConst * rounds (n+H+2)^4 :=
  Nat.le_trans (BooleanGraph.bounded_depth (graph m n H) hi) (solveD_log4 n H)

theorem layered_bus (m H : Nat) (hi : i < n) :
    DivBus (layered m n H) (H+2) (solveD n H) (layeredOut m n H i) := by
  intro j hj
  have h := (graph_built m n H).2 i hi j hj
  have hl := (BooleanGraph.pin_spec _ h.1 h.2).1
  exact ⟨hl, BooleanGraph.bounded_depth _ hl⟩

theorem layered_read (m H : Nat) (xs : List Bool) (hi : i < n) :
    signedAt (layered m n H) xs (H+2) (layeredOut m n H i) =
      signedAt (graph m n H) xs (H+2) (outputs m n H i) := by
  have h : Rep (dagTrace (layered m n H) xs) ((graph m n H).eval xs)
      (layered m n H).size (solveD n H) (H+2) (layeredOut m n H i)
      (fun j => .var (outputs m n H i j)) := by
    intro j hj
    have hb := layered_bus m H hi j hj
    have hg := (graph_built m n H).2 i hi j hj
    exact ⟨hb.1, (BooleanGraph.pin_spec _ hg.1 hg.2).2 xs, hb.2⟩
  exact h.signedAt_eq

theorem layered_correct (h : Bounds m n H F) :
    VecAt (layered m n H) (tape n H F) (solveD n H) (H+2) n (layeredOut m n H) (solve m n F) :=
  fun _ hi => ⟨layered_bus m H hi, (layered_read m H _ hi).trans (graph_eval h hi)⟩

private theorem layer_size {k s : Nat} (C : Replay.Dag) (d : Nat) (hc : C.size ≤ (s+2)^k) :
    (BooleanGraph.bounded C d).size ≤ (s+2)^(k+1+k) := by
  have hh : BooleanGraph.height C d ≤ C.size := Nat.min_le_right _ _
  have hp : 0 < (s+2)^k := Nat.pow_pos (by omega)
  have hm := Nat.mul_le_mul_left ((s+2)^k) (by omega : 2 ≤ s+2)
  change (BooleanGraph.height C d+1)*C.size ≤ _
  rw [Nat.pow_add, Nat.pow_succ]
  exact Nat.mul_le_mul (by omega) hc

/-- Both resource bounds are independent of the system and its boundary estimates. -/
theorem layered_budget : ∃ k, ∀ m n H,
    let C := layered m n H
    C.inputs = inputBits n H ∧ C.size ≤ (n+H+2)^k ∧
      ∀ i, i < C.size → C.depth i ≤ depthConst * rounds (n+H+2)^4 := by
  obtain ⟨k,hk⟩ := graph_polynomial
  exact ⟨k+1+k, fun m n H => ⟨rfl, layer_size _ (solveD n H) (hk m n H), fun _ hi => layered_depth hi⟩⟩

/-- For nonempty tables the tape itself dominates both dimensions. -/
theorem tape_budget : ∃ k, ∀ m n H, 0 < n →
    let C := layered m n H
    C.size ≤ (C.inputs+2)^k ∧ ∀ i, i < C.size → C.depth i ≤ depthConst * rounds (C.inputs+2)^4 := by
  obtain ⟨k,hk⟩ := layered_budget
  refine ⟨k,fun m n H hn => ?_⟩
  obtain ⟨he,hs,hd⟩ := hk m n H
  have hl : n+H+2 ≤ (layered m n H).inputs+2 := by
    have hw : n ≤ inputWords n := by unfold inputWords; omega
    have := Nat.le_mul_of_pos_left H (Nat.lt_of_lt_of_le hn hw)
    rw [he, inputBits, Nat.mul_add]
    omega
  have hr := (rounds_spec (n+H+2) _).mpr (Nat.le_trans hl (rounds_cover _))
  exact ⟨Nat.le_trans hs (Nat.pow_le_pow_left hl _), fun i hi =>
    Nat.le_trans (hd i hi) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr 4))⟩

#print axioms layered_correct
#print axioms layered_budget
#print axioms tape_budget

end CCV.MixedDag
