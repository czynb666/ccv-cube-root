import CCV.LayerCursor.Packed
import CCV.LayerCursor.Queries
import CCV.LayerCursor.Space

namespace CCV.LayerCursor.Packed
open MuxCursor Replay SeriesDag RowLayout IndexExpr

/-- The one remaining interface. A single fixed source loop must compute
    the original gate at legal IDs of actual shapes, not at malformed size
    codes. It need not compute a depth, a copy or an output address. -/
def Complete (a : Code) : Prop :=
  ∀ w n m cap i, i < (Encoded.graph w n m cap).size →
    a.Spec (encode w n m cap) i ((Encoded.graph w n m cap).gate i)

variable {a : Code}

theorem complete_iff : Complete a ↔ ∀ w n m cap, Source shape a (encode w n m cap) := by
  have eq (w n m cap : Nat) : Source shape a (encode w n m cap) ↔
      ∀ i, i < (Encoded.graph w n m cap).size →
        a.Spec (encode w n m cap) i ((Encoded.graph w n m cap).gate i) := by
    unfold Source
    rw [(represents w n m cap).graph]
  exact ⟨fun h w n m cap => (eq w n m cap).mpr (h w n m cap),
    fun h w n m cap => (eq w n m cap).mp (h w n m cap)⟩

theorem Complete.source (ha : Complete a) (w n m cap : Nat) : Source shape a (encode w n m cap) :=
  complete_iff.mp ha w n m cap

/-- The known row, mux and tap queries can be discharged before lifting. -/
theorem complete_of_rest (rest : Code)
    (h : ∀ w n m cap i, i < (Encoded.graph w n m cap).size →
      ¬ Linked.Known shape (encode w n m cap) i →
        rest.Spec (encode w n m cap) i ((Encoded.graph w n m cap).gate i)) :
    Complete (Linked.attach shape rest) := by
  apply complete_iff.mpr
  intro w n m cap
  apply Machine.of_rest
  rw [(represents w n m cap).graph]
  exact h w n m cap

def power := 6 * Lift.degree shape

theorem size (w n m cap : Nat) :
    (BooleanGraph.net w n m cap).size ≤ (inputs w n m + 2)^power := by
  have hg := Lift.gates shape (encode w n m cap) (Encoded.depthBound w n m cap)
  rw [(represents w n m cap).graph] at hg
  rw [power, Nat.pow_mul]
  exact Nat.le_trans hg (Nat.pow_le_pow_left (polynomial w n m cap) _)

theorem scale (k w n m cap : Nat) :
    k * sizeBits (encode w n m cap) ≤ k * 6 * sizeBits (inputs w n m) := by
  rw [Nat.mul_assoc k 6]
  exact Nat.mul_le_mul_left k (bits w n m cap)

/-- Both generators have the same input and output word width. The
    generator for every copy has logarithmic work space in `L` itself. -/
theorem generators (ha : Complete a) (w n m cap : Nat) :
    let z := encode w n m cap
    let P := parameter z
    let W := Machine.width shape a z
    let K := Machine.exponent shape a
    let C := Machine.gateCost shape a
    let F := Encoded.graph w n m cap
    let G := BooleanGraph.net w n m cap
    let L := inputs w n m
    G.inputs = L ∧ G.size ≤ (L+2)^power ∧ (∀ i, i < G.size → G.depth i ≤ depthConstant * order cap L) ∧
      W ≤ K * 6 * sizeBits L ∧ C * sizeBits z ≤ C * 6 * sizeBits L ∧
      Implements a.gen P F W ((a.body.regs * K + 1) * sizeBits z) ∧
      Implements (Machine.gates shape a) P G W (C * sizeBits z) := by
  have rep := represents w n m cap
  have hs := ha.source w n m cap
  exact ⟨(Lift.inputs_eq _ _).trans (Encoded.graph_size w n m cap).1, size w n m cap,
    fun _ hi => all_depth w n m cap hi, scale _ w n m cap, scale _ w n m cap,
    Machine.original rep hs, Machine.layered rep hs⟩

theorem requests (a : Code) (w m cap : Nat) {n : Nat} {q : Port} (hq : q.Valid n) :
    let z := encode w n m cap
    let W := Machine.width shape a z
    let u := Readout.pin w n m cap q
    let f := (Machine.root shape).gen
    let F := Machine.rootCost shape a
    num (word W (Address.request q)) = Address.request q ∧ num (word W u) = u ∧
      F * sizeBits z ≤ F * 6 * sizeBits (inputs w n m) ∧
      Run f.step f.cost (F * sizeBits z) (f.start (parameter z) none (word W (Address.request q)))
        (f.stop .inp (word W u)) := by
  have rep := represents w n m cap
  have hf := Machine.fits a rep hq
  exact ⟨hf.1, hf.2, scale _ w n m cap, Machine.address a rep hq⟩

#print axioms complete_iff
#print axioms complete_of_rest
#print axioms size
#print axioms generators
#print axioms requests

end CCV.LayerCursor.Packed
