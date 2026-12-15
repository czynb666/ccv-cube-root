import CCV.LayerCursor.Machine
import CCV.MuxCursor.Linked

namespace CCV.LayerCursor.Machine
open IndexExpr MuxCursor Replay Sharing

variable {S : Shape} {a : Code} {z d i j t l r : Nat} {op : Op}

theorem lane_fit (a : Code) (hi : i < (S.family z).size)
    (ht : t ≤ BooleanGraph.height (S.family z) d) :
    num (word (width S a z) (t*(S.family z).size+i)) = t*(S.family z).size+i := by
  have u : t*(S.family z).size+i < (BooleanGraph.bounded (S.family z) d).size :=
    lane_bound (Nat.lt_succ_of_le ht) hi
  exact num_word (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le u (Lift.gates S z d))
    (Expr.fit_degree z (Nat.le_trans (Lift.degree_le S a) (gate_le S a))))

/-- Pointwise lifting also works for an incomplete original program. -/
theorem copied (hi : i < (S.family z).size) (hs : a.Spec z i ((S.family z).gate i))
    (ht : t ≤ BooleanGraph.height (S.family z) d) :
    GateRuns (gates S a) (parameter z) (width S a z) (gateCost S a * sizeBits z)
      (t*(S.family z).size+i) (BooleanGraph.copy (S.family z).size t ((S.family z).gate i)) := by
  have u : t*(S.family z).size+i < (BooleanGraph.bounded (S.family z) d).size :=
    lane_bound (Nat.lt_succ_of_le ht) hi
  have h := Lift.spec (a := a) u (by rw [(lane_unpack t hi).2]; exact hs)
  rw [Lift.gate_eq, (lane_unpack t hi).1, (lane_unpack t hi).2] at h
  exact h.runs_of_le (gate_le S a)

theorem binary_zero (hi : i < (S.family z).size) (hs : a.Spec z i ((S.family z).gate i))
    (hg : (S.family z).gate i = .bin op l r) :
    GateRuns (gates S a) (parameter z) (width S a z) (gateCost S a * sizeBits z) i (.lit false) := by
  have h := copied hi hs (Nat.zero_le (BooleanGraph.height (S.family z) 0))
  rw [Nat.zero_mul, Nat.zero_add, hg] at h
  exact h

/-- All three runs, including the two actual parent strings. No use of
    gate coverage at either of the parents is needed for these queries. -/
theorem parents (hi : i < (S.family z).size) (hs : a.Spec z i ((S.family z).gate i))
    (hg : (S.family z).gate i = .bin op l r) (ht : t+1 ≤ BooleanGraph.height (S.family z) d) :
    let N := (S.family z).size
    let g := gates S a
    let W := width S a z
    let u := (t+1)*N+i
    let ask := fun q out => Run g.step g.cost (gateCost S a * sizeBits z)
      (g.start (parameter z) q (word W u)) (g.stop (.bin op) out)
    ask none [] ∧ ask (some false) (word W (t*N+l)) ∧ ask (some true) (word W (t*N+r)) ∧
      num (word W u) = u ∧ num (word W (t*N+l)) = t*N+l ∧ num (word W (t*N+r)) = t*N+r := by
  have h := copied hi hs ht
  rw [hg, BooleanGraph.copy] at h
  obtain ⟨tag, left, right⟩ := GateRuns.bin_iff.mp h
  obtain ⟨hl, hr⟩ := (S.family z).bin_lt_size hi hg
  exact ⟨tag, left, right, lane_fit a hi ht, lane_fit a hl (Nat.le_of_succ_le ht),
    lane_fit a hr (Nat.le_of_succ_le ht)⟩

theorem input (hi : i < (S.family z).size) (hs : a.Spec z i ((S.family z).gate i))
    (hg : (S.family z).gate i = .inp j) (ht : t ≤ BooleanGraph.height (S.family z) d) :
    GateRuns (gates S a) (parameter z) (width S a z) (gateCost S a * sizeBits z)
      (t*(S.family z).size+i) (.inp j) ∧ num (word (width S a z) j) = j := by
  have h := copied hi hs ht
  rw [hg, BooleanGraph.copy] at h
  exact ⟨h, num_word (Nat.lt_of_lt_of_le ((S.family z).inp_lt hi hg)
    (Nat.le_trans (S.inputs_le z) (Expr.fit_degree z (Nat.le_trans (Lift.base_le S a) (gate_le S a)))))⟩

def query (S : Shape) (a : Code) (z d i : Nat) : Prop :=
  let C := BooleanGraph.bounded (S.family z) d
  i < C.size ∧ GateRuns (gates S a) (parameter z) (width S a z)
    (gateCost S a * sizeBits z) i (C.gate i)

theorem known (h : Linked.Known S z i) (ht : t ≤ BooleanGraph.height (S.family z) d) :
    query S (Linked.program S) z d (t*(S.family z).size+i) := by
  have u : t*(S.family z).size+i < (BooleanGraph.bounded (S.family z) d).size :=
    lane_bound (Nat.lt_succ_of_le ht) h.lt
  exact ⟨u, (Lift.spec (a := Linked.program S) u (by
    rw [(lane_unpack t h.lt).2]; exact h.spec _)).runs_of_le (gate_le S _)⟩

/-- Unconditional for every output mux slot and the previous-layer
    copies of its two predecessors, with the same fixed partial code. -/
theorem one_hop (hi : Graph.InMux S z i) (hg : (S.family z).gate i = .bin op l r)
    (ht : t+1 ≤ BooleanGraph.height (S.family z) d) :
    let N := (S.family z).size
    let ask := query S (Linked.program S) z d
    ask ((t+1)*N+i) ∧ ask (t*N+l) ∧ ask (t*N+r) := by
  obtain ⟨hl,hr⟩ := Linked.parents_known hi hg
  exact ⟨known (.inl (.inr hi)) ht, known hl (Nat.le_of_succ_le ht), known hr (Nat.le_of_succ_le ht)⟩

theorem of_rest (rest : Code) (hr : ∀ i, i < (S.family z).size → ¬ Linked.Known S z i →
    rest.Spec z i ((S.family z).gate i)) : Source S (Linked.attach S rest) z :=
  fun i hi => Linked.spec rest hi (hr i hi)

#print axioms copied
#print axioms binary_zero
#print axioms parents
#print axioms input
#print axioms known
#print axioms one_hop
#print axioms of_rest

end CCV.LayerCursor.Machine
