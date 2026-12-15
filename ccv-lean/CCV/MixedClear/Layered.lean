import CCV.MixedClear.Graph
import CCV.BooleanGraph

namespace CCV.MixedClear
open Sharing Series MixedSeries MixedBridge

/-- A stand-alone DAG with bounded depth even outside the output cones. -/
def layered (m n b : Nat) := BooleanGraph.bounded (graph m n b) (runD n b)

private def raised (C : Replay.Dag) (d : Nat) (a : Bus) : Bus := fun j => BooleanGraph.pin C d (a j)

def layeredOut (m n b : Nat) : Bus × MixedDag.Lines :=
  let up := raised (graph m n b) (runD n b)
  let a := outputs m n b
  (up a.1, fun i => up (a.2 i))

variable {m n b : Nat} {F : System Rat} {R : System Fraction}

private theorem raise_bus {C : Replay.Dag} {w d : Nat} {a : Bus} (h : DivBus C w d a) :
    DivBus (BooleanGraph.bounded C d) w d (raised C d a) ∧ ∀ xs,
      busValue (BooleanGraph.bounded C d) xs w (raised C d a) = busValue C xs w a ∧
      signedAt (BooleanGraph.bounded C d) xs w (raised C d a) = signedAt C xs w a := by
  have hb : DivBus (BooleanGraph.bounded C d) w d (raised C d a) := by
    intro j hj
    have hl := (BooleanGraph.pin_spec C (h j hj).1 (h j hj).2).1
    exact ⟨hl,BooleanGraph.bounded_depth C hl⟩
  refine ⟨hb, fun xs => ?_⟩
  have hr : Rep (dagTrace (BooleanGraph.bounded C d) xs) (C.eval xs) (BooleanGraph.bounded C d).size
      d w (raised C d a) (fun j => .var (a j)) := fun j hj =>
    ⟨(hb j hj).1,(BooleanGraph.pin_spec C (h j hj).1 (h j hj).2).2 xs,(hb j hj).2⟩
  exact ⟨hr.busValue_eq,hr.signedAt_eq⟩

theorem layered_buses (m n b : Nat) :
    DivBus (layered m n b) (width n b) (runD n b) (layeredOut m n b).1 ∧
    ∀ i, i < n → DivBus (layered m n b) (width n b) (runD n b) ((layeredOut m n b).2 i) := by
  obtain ⟨_,hd,hy⟩ := graph_built m n b
  exact ⟨(raise_bus hd).1,fun i hi => (raise_bus (hy i hi)).1⟩

theorem layered_correct (h : SmallInput n b R) (hr : Presents n R F) (ho : Ordered m n F) :
    Answer (layered m n b) (tape n b R) (runD n b) m n b (layeredOut m n b) R := by
  have ha := graph_correct h hr ho
  obtain ⟨hd,he⟩ := raise_bus ha.den
  refine ⟨hd,(he _).1.trans ha.value,fun i hi => ?_⟩
  have hw := ha.vec i hi
  obtain ⟨hb,hv⟩ := raise_bus hw.bus
  exact ⟨hb,(hv _).2.trans hw.value⟩

theorem layered_budget : ∃ k, ∀ m n b,
    let C := layered m n b
    C.inputs = inputN n b ∧ C.size ≤ (n+b+2)^k ∧
      ∀ i, i < C.size → C.depth i ≤ runConst * rounds (n+b+2)^4 := by
  obtain ⟨k,hk⟩ := graph_polynomial
  refine ⟨k+1+k,fun m n b => ⟨rfl,?_,fun _ hi =>
    Nat.le_trans (BooleanGraph.bounded_depth (graph m n b) hi) (runD_log4 n b)⟩⟩
  have h := hk m n b
  have hm : BooleanGraph.height (graph m n b) (runD n b) ≤ (graph m n b).size := Nat.min_le_right _ _
  have hp : 0 < (n+b+2)^k := Nat.pow_pos (by omega)
  have hw := Nat.mul_le_mul_left ((n+b+2)^k) (by omega : 2 ≤ n+b+2)
  change (BooleanGraph.height (graph m n b) (runD n b)+1)*(graph m n b).size ≤ _
  rw [Nat.pow_add, Nat.pow_succ]
  exact Nat.mul_le_mul (by omega) h

/-- With at least one entry, both shape parameters are charged to tape bits. -/
theorem tape_budget : ∃ k, ∀ m n b, 0 < n →
    let C := layered m n b
    C.size ≤ (C.inputs+2)^k ∧ ∀ i, i < C.size → C.depth i ≤ runConst * rounds (C.inputs+2)^4 := by
  obtain ⟨k,hk⟩ := layered_budget
  refine ⟨k,fun m n b hn => ?_⟩
  obtain ⟨hin,hs,hd⟩ := hk m n b
  have hl : n+b+2 ≤ (layered m n b).inputs+2 := by
    have := Nat.le_mul_of_pos_left b (by omega : 0 < (n+n*n+n*n*n)*2)
    rw [hin, inputN, Nat.mul_add]
    omega
  have ht := (rounds_spec (n+b+2) _).mpr (Nat.le_trans hl (rounds_cover _))
  exact ⟨Nat.le_trans hs (Nat.pow_le_pow_left hl _),fun i hi => Nat.le_trans (hd i hi)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _))⟩

#print axioms layered_buses
#print axioms layered_correct
#print axioms layered_budget
#print axioms tape_budget

end CCV.MixedClear
