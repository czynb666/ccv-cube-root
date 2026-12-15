import CCV.MuxCursor.Roots
import CCV.MuxCursor.Source

namespace CCV.MuxCursor.Linked
open Replay Sharing SeriesDag IndexExpr
open CCV.IndexExpr.Shape (dim)

variable (S : Shape)

def Known (z i : Nat) := Graph.Covered S z i ∨ Roots.IsTap S z i

def withTaps (rest : Code) :=
  Code.select (Roots.owns S) (Graph.ofExpr S (Roots.gate S)) rest

def attach (rest : Code) := Graph.assemble S (withTaps S rest)

/-- No oracle on the complement. This concrete instance needs no further
    code for queries on `Known`, including all immediate mux predecessors. -/
def program := attach S (Graph.ofExpr S (.lit false))

variable {S} {z i p j l r t : Nat} {op : Op}

theorem Known.lt (h : Known S z i) : i < (S.family z).size :=
  h.elim Graph.Covered.lt Roots.IsTap.valid

theorem withTaps_spec (rest : Code) (hs : ¬ Roots.IsTap S z i → rest.Spec z i ((S.family z).gate i)) :
    (withTaps S rest).Spec z i ((S.family z).gate i) := by
  apply Code.select_spec
  split
  · rename_i on
    have h := (Roots.owns_iff S z i).mp on
    rw [← h.eval]
    exact Code.patch_spec (TreeCursor.Patch.straight_matches ..)
      (Nat.lt_of_lt_of_le h.valid (S.gates z))
  · rename_i off
    exact hs (fun h => off ((Roots.owns_iff S z i).mpr h))

theorem spec (rest : Code) (hi : i < (S.family z).size)
    (hs : ¬ Known S z i → rest.Spec z i ((S.family z).gate i)) :
    (attach S rest).Spec z i ((S.family z).gate i) :=
  Graph.assemble_spec _ hi fun hc => withTaps_spec rest fun ht =>
    hs (fun h => ht (h.resolve_left hc))

theorem Known.spec (h : Known S z i) (rest : Code) :
    (attach S rest).Spec z i ((S.family z).gate i) :=
  Linked.spec rest h.lt (fun hn => False.elim (hn h))

theorem Known.runs (h : Known S z i) (rest : Code) :
    let a := attach S rest
    GateRuns a.gen (parameter z) (a.width z) (a.space z) i ((S.family z).gate i) :=
  (h.spec rest).runs

theorem packRuns (S : Shape) (rest : Code) (z : Nat) :
    let a := attach S rest
    Graph.Tail S z a.gen (a.width z) (a.space z) := Graph.assemble_packRuns S (withTaps S rest) z

theorem wire_known (hp : p < 2*dim S.n z) (q : Nat) : Known S z (Graph.wire S z p q) := by
  simp only [Graph.wire, Encoded.muxWire]
  split
  · exact .inl (Graph.address_covered hp ‹_›)
  split
  · exact .inr ⟨_, ‹_›, rfl⟩
  · exact .inl (Graph.address_covered hp (q := 0) (by omega))

theorem parents_known (hi : Graph.InMux S z i) (hg : (S.family z).gate i = .bin op l r) :
    Known S z l ∧ Known S z r := by
  obtain ⟨p, j, hp, hj, eq⟩ := (Lane.range_iff (dim S.w z) (dim S.n z) (dim S.m z)
    (dim S.cap z) i).mp hi
  rw [eq, Shape.family, Lane.block_gate (dim S.w z) (dim S.m z) (dim S.cap z) hp hj] at hg
  exact Source.parents (wire_known (S := S) (z := z) hp)
    (h := Encoded.muxHeight (11*dim S.n z)) (e := Encoded.muxExpr (11*dim S.n z))
    (b := Graph.first S z + p * Graph.size S z) (j := j)
    (fun _ hq => .inl (.inr (Graph.inside hp hq))) hg

/-- The same generator answers the three queries at the gate and at both
    parents. This is a one-hop closure statement, not a full cone theorem. -/
theorem one_hop (hi : Graph.InMux S z i) (hg : (S.family z).gate i = .bin op l r) :
    let a := program S
    let ask := fun j => GateRuns a.gen (parameter z) (a.width z) (a.space z) j ((S.family z).gate j)
    ask i ∧ ask l ∧ ask r := by
  obtain ⟨hl, hr⟩ := parents_known hi hg
  exact ⟨Known.runs (.inl (.inr hi)) _, hl.runs _, hr.runs _⟩

theorem data_runs (ht : t < 11*dim S.n z) :
    let a := program S
    let u := Roots.pin S z t
    u < Graph.first S z ∧ (S.family z).gate u = Tap.answer (Roots.stride S z) u ∧
      GateRuns a.gen (parameter z) (a.width z) (a.space z) u (Tap.answer (Roots.stride S z) u) := by
  intro a u
  have h : Roots.IsTap S z u := ⟨t, ht, rfl⟩
  refine ⟨h.lt, h.eq, ?_⟩
  rw [← h.eq]
  exact Known.runs (.inr h) _

theorem mux_runs (hp : p < 2*dim S.n z) (hj : j < Graph.size S z) :
    let a := program S
    let u := Graph.idAt S z p j
    GateRuns a.gen (parameter z) (a.width z) (a.space z) u ((S.family z).gate u) :=
  Known.runs (.inl (.inr (Graph.inside hp hj))) _

theorem uniform_of_code (S : Shape) (rest : Code)
    (hr : ∀ z i, i < (S.family z).size → ¬ Known S z i → rest.Spec z i ((S.family z).gate i)) :
    let a := attach S rest
    LogUniform a.gen S.family a.exponent a.budget :=
  Graph.uniform_of_code S (withTaps S rest) (fun z i hi hc => withTaps_spec rest
    (fun ht => hr z i hi (fun h => ht (h.resolve_left hc))))

theorem uniform_of_rest (S : Shape) (rest : GateExpr 1)
    (hr : ∀ z i, i < (S.family z).size → ¬ Known S z i →
      rest.eval z (arg i) = (S.family z).gate i) :
    let a := attach S (Graph.ofExpr S rest)
    LogUniform a.gen S.family a.exponent a.budget := by
  apply uniform_of_code
  intro z i hi hn
  rw [← hr z i hi hn]
  exact Code.patch_spec (TreeCursor.Patch.straight_matches ..) (Nat.lt_of_lt_of_le hi (S.gates z))

#print axioms Known.runs
#print axioms packRuns
#print axioms wire_known
#print axioms parents_known
#print axioms one_hop
#print axioms data_runs
#print axioms mux_runs
#print axioms uniform_of_code
#print axioms uniform_of_rest

end CCV.MuxCursor.Linked
