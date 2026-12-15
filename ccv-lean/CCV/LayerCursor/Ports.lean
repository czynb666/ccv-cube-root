import CCV.LayerCursor.Queries
import CCV.LayerCursor.Packed

namespace CCV.LayerCursor.Machine
open MuxCursor IndexExpr Replay Sharing
open IndexExpr.Shape (dim)

/-- Two real runs, using exactly the same tape as output of the first
    and input to the second. No claim yet about evaluation of a cone. -/
def Routed (S : Shape) (z w n m cap : Nat) (q : Port) : Prop :=
  let a := Linked.program S
  let u := Readout.pin w n m cap q
  let W := width S a z
  let g := (root S).gen
  let C := BooleanGraph.net w n m cap
  u < C.size ∧ num (word W u) = u ∧
    Run g.step g.cost (rootCost S a * sizeBits z)
      (g.start (parameter z) none (word W (Address.request q))) (g.stop .inp (word W u)) ∧
    GateRuns (gates S a) (parameter z) W (gateCost S a * sizeBits z) u (C.gate u)

variable {S : Shape} {z w n m cap p : Nat} {q : Port}

theorem route (h : Represents S z w n m cap) (hq : q.Valid n)
    (hk : Linked.Known S z (q.address w n m cap)) : Routed S z w n m cap q := by
  have r := known hk (Nat.le_refl (BooleanGraph.height (S.family z)
    (SeriesDag.Encoded.depthBound w n m cap)))
  unfold query at r
  dsimp only at r
  rw [h.graph] at r
  exact ⟨r.1, (fits _ h hq).2, address _ h hq, r.2⟩

theorem pair (h : Represents S z w n m cap) (hp : p < 2*n) :
    Routed S z w n m cap (.present p) ∧ Routed S z w n m cap (.value p) := by
  have hv : p < 2*dim S.n z := by rwa [h.records]
  constructor
  · apply route (q := .present p) h hp
    rw [← h.address]
    exact .inl (.inl (TreeCursor.Graph.present_front hv))
  · apply route (q := .value p) h hp
    rw [← h.address]
    have hn : 0 < Graph.size S z := slots_pos _
    exact .inl (.inr (Graph.inside hv (show Graph.size S z-1 < Graph.size S z by omega)))

/-- No original-gate hypothesis: the partial cursor already covers both
    port descriptors for all actual (including clipped) sizes. -/
theorem real_pair (w m cap : Nat) (hp : p < 2*n) :
    let z := Packed.encode w n m cap
    Routed Packed.shape z w n m cap (.present p) ∧ Routed Packed.shape z w n m cap (.value p) :=
  pair (Packed.represents w n m cap) hp

#print axioms route
#print axioms pair
#print axioms real_pair

end CCV.LayerCursor.Machine
