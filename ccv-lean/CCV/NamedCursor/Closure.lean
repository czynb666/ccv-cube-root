import CCV.NamedCursor.Encoder

namespace CCV.NamedCursor.Plan
open Replay NamedGraph IndexExpr Sharing
open CCV.MuxCursor (Code)

variable (P : NamedCursor.Plan) (c : Code)

def program := P.linked P.encoder c

/-- The one interface that remains is on the *local*, unshifted core.
    Known addresses can be omitted, even if the program is partial there. -/
theorem gap_iff (z : Nat) : P.Gap c z ↔
    let graph := SeriesDag.Encoded.graph (bits (P.M z) (P.W z) (P.N z)) (rows (P.W z) (P.N z))
      (P.M z) (P.S z)
    ∀ i, i < graph.size → ¬ MuxCursor.Linked.Known P.shape z i → c.Spec z i (graph.gate i) := Iff.rfl

theorem core_spec {z : Nat} (h : P.Gap c z) (i : Nat) (hi : i < (P.middle z).size) :
    (MuxCursor.Linked.attach P.shape c).Spec z i ((P.middle z).gate i) :=
  MuxCursor.Linked.spec (S := P.shape) c hi (h i hi)

theorem core_uniform (h : ∀ z, P.Gap c z) :
    let a := MuxCursor.Linked.attach P.shape c
    LogUniform a.gen P.middle a.exponent a.budget :=
  MuxCursor.Linked.uniform_of_code P.shape c h

theorem spec {z : Nat} (h : P.Gap c z) (i : Nat) (hi : i < (P.family z).size) :
    (P.program c).Spec z i ((P.family z).gate i) :=
  P.linked_spec P.encoder c (P.encodes z) h i hi

theorem uniform (h : ∀ z, P.Gap c z) :
    let a := P.program c
    LogUniform a.gen P.family a.exponent a.budget :=
  P.linked_uniform P.encoder c P.encodes h

/-- Direct closure for a supplied uniform program on Encoded.graph.
    The front, both relocations and the final selector are constructed here. -/
theorem of_core (h : ∀ z i, i < (P.middle z).size → c.Spec z i ((P.middle z).gate i)) :
    let a := P.stitch P.encoder c
    LogUniform a.gen P.family a.exponent a.budget :=
  P.stitch_uniform P.encoder c P.encodes h

theorem of_expr (g : GateExpr 1)
    (h : ∀ z i, i < (P.middle z).size → ¬ MuxCursor.Linked.Known P.shape z i →
      g.eval z (arg i) = (P.middle z).gate i) :
    let a := P.program (MuxCursor.Graph.ofExpr P.shape g)
    LogUniform a.gen P.family a.exponent a.budget := by
  apply P.uniform
  intro z i hi hn
  rw [P.shape_eq, ← h z i hi hn]
  exact MuxCursor.Code.patch_spec (TreeCursor.Patch.straight_matches ..)
    (Nat.lt_of_lt_of_le hi (P.shape.gates z))

variable {z i j : Nat}

theorem front_query (hi : i < (P.first z).size) :
    P.Answers P.encoder c z i ((P.first z).gate i) := by
  have hp : i < (P.prefixDag z).size := Nat.lt_of_lt_of_le hi (Nat.le_add_right ..)
  have he : (P.family z).gate i = (P.first z).gate i := by
    change (splice (P.prefixDag z) (P.tail z) (P.bridge z)).gate i = _
    rw [splice, extend_gate_old _ _ hp]
    change (splice (P.first z) (P.middle z) (P.connect z)).gate i = _
    rw [splice, extend_gate_old _ _ hi]
  refine ⟨Nat.lt_of_lt_of_le hp (Nat.le_add_right ..), he, ?_⟩
  rw [← he]
  exact P.first_spec _ _ hi (P.encodes z i hi)

def Served (z i : Nat) : Prop := P.Answers P.encoder c z i ((P.family z).gate i)

theorem served {g : Gate} (h : P.Answers P.encoder c z i g) : P.Served c z i := by
  unfold Served
  rw [h.2.1]; exact h

theorem bridge_query (hi : i < (P.tail z).inputs) : P.Served c z (P.bridge z i) := by
  let q := channels (P.W z) (P.N z)
  change i < q + q at hi
  rw [bridge, feed]
  split
  · next h =>
    exact P.served c (P.front_query c (P.connect_lt z _ (by unfold lanes; omega)))
  · next h =>
    change ¬ i < q at h
    exact P.served c (P.known P.encoder c (P.value_known (p := i-q) (z := z) (by omega)))

/-- Physical copies at both boundaries, and the very same code answers
    queries at every wire to which a copy is connected. -/
theorem reconnect (z : Nat) :
    (∀ i, i < (P.middle z).inputs →
      P.Answers P.encoder c z ((P.first z).size+i) (.bin .or (P.connect z i) (P.connect z i)) ∧
      P.Served c z (P.connect z i)) ∧
    (∀ i, i < (P.tail z).inputs →
      P.Answers P.encoder c z ((P.prefixDag z).size+i) (.bin .or (P.bridge z i) (P.bridge z i)) ∧
      P.Served c z (P.bridge z i)) := by
  constructor
  · intro i hi
    exact ⟨P.data_copy P.encoder c (by rwa [P.middle_inputs] at hi),
      P.served c (P.front_query c (P.contact_lt z i hi))⟩
  · exact fun _ hi => ⟨P.feed_copy P.encoder c hi,P.bridge_query c hi⟩

theorem tail_query (hi : i < (P.tail z).size) : P.Served c z ((P.prefixDag z).size+i) :=
  P.served c (P.suffix P.encoder c hi)

theorem tail_parents {l r : Nat} {op : Op} (hi : i < (P.tail z).size)
    (hg : (P.family z).gate ((P.prefixDag z).size+i) = .bin op l r) :
    P.Served c z l ∧ P.Served c z r := by
  rw [P.tail_gate hi] at hg
  cases e : (P.tail z).gate i with
  | lit => rw [e] at hg; cases hg
  | inp a =>
    rw [e] at hg; cases hg
    have h := P.bridge_query c ((P.tail z).inp_lt hi e)
    exact ⟨h,h⟩
  | bin op a b =>
    rw [e] at hg; cases hg
    obtain ⟨ha,hb⟩ := (P.tail z).bin_lt hi e
    exact ⟨P.tail_query c (Nat.lt_trans ha hi), P.tail_query c (Nat.lt_trans hb hi)⟩

#print axioms core_uniform
#print axioms uniform
#print axioms of_core
#print axioms of_expr
#print axioms reconnect
#print axioms tail_parents

end CCV.NamedCursor.Plan
