import CCV.NamedCursor.Stitch
import CCV.MuxCursor.Linked

namespace CCV.NamedCursor.Plan
open Replay Sharing NamedGraph IndexExpr MuxCursor

variable (P : NamedCursor.Plan) (f c : Code)

/-- `c` only sees missing local addresses in the original Encoded.graph. -/
def linked := P.stitch f (Linked.attach P.shape c)
def Gap (z : Nat) : Prop := ∀ i, i < (P.shape.family z).size → ¬ Linked.Known P.shape z i →
  c.Spec z i ((P.shape.family z).gate i)

def Answers (z i : Nat) (g : Gate) : Prop :=
  i < (P.family z).size ∧ (P.family z).gate i = g ∧ (P.linked f c).Spec z i g

variable {P f c} {z i j l r p : Nat} {op : Op} {g : Gate}

theorem Answers.runs (h : P.Answers f c z i g) :
    let a := P.linked f c
    GateRuns a.gen (parameter z) (a.width z) (a.space z) i g := h.2.2.runs

theorem Answers.parents (h : P.Answers f c z i (.bin op l r)) :
    let a := P.linked f c
    let W := a.width z
    let ask := fun q out => Run a.gen.step a.gen.cost (a.space z)
      (a.gen.start (parameter z) q (word W i)) (a.gen.stop (.bin op) out)
    ask none [] ∧ ask (some false) (word W l) ∧ ask (some true) (word W r) ∧
      num (word W i) = i ∧ num (word W l) = l ∧ num (word W r) = r := by
  intro a W ask
  have hi : i < 2^W := Nat.lt_of_lt_of_le h.2.2.1 (Expr.fit_degree z a.radius_le)
  obtain ⟨hl, hr⟩ := (P.family z).bin_lt h.1 h.2.1
  obtain ⟨ht, hf, hs⟩ := GateRuns.bin_iff.mp h.runs
  exact ⟨ht, hf, hs, num_word hi, num_word (Nat.lt_trans hl hi), num_word (Nat.lt_trans hr hi)⟩

variable (P f c)

theorem linked_spec (hf : ∀ i, i < (P.first z).size → f.Spec z i ((P.first z).gate i))
    (hc : P.Gap c z) (i : Nat) (hi : i < (P.family z).size) :
    (P.linked f c).Spec z i ((P.family z).gate i) :=
  P.stitch_spec f (Linked.attach P.shape c) hf (fun j hj => Linked.spec c hj (hc j hj)) i hi

theorem known (hi : Linked.Known P.shape z i) : P.Answers f c z ((P.first z).size+i)
    (shift (P.first z).size (P.connect z) ((P.middle z).gate i)) := by
  have h := P.middle_gate (z := z) hi.lt
  refine ⟨Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi.lt (P.first z).size)
    (Nat.le_add_right _ (P.tail z).size), h, ?_⟩
  rw [← h]
  exact P.middle_spec f _ hi.lt (hi.spec c)

theorem suffix (hi : i < (P.tail z).size) : P.Answers f c z ((P.prefixDag z).size+i)
    (shift (P.prefixDag z).size (P.bridge z) ((P.tail z).gate i)) := by
  have h := P.tail_gate hi
  refine ⟨Nat.add_lt_add_left hi _, h, ?_⟩
  rw [← h]
  exact P.tail_spec f _ hi

theorem data_copy (hi : i < dataLen (P.M z) (P.W z) (P.N z)) :
    P.Answers f c z ((P.first z).size+i) (.bin .or (P.connect z i) (P.connect z i)) := by
  have hin : i < RowLayout.inputs (bits (P.M z) (P.W z) (P.N z)) (rows (P.W z) (P.N z)) (P.M z) := hi
  have hk : Linked.Known P.shape z i := by
    refine .inl (.inl (.inl ?_))
    let t := TreeCursor.Graph.front P.shape
    change i < RowLayout.inputs (t.W z) (t.N z) (t.M z)
    unfold t
    rw [TreeCursor.Graph.width, TreeCursor.Graph.records, TreeCursor.Graph.external, RowLayout.field_inputs]
    exact hin
  have he : (P.middle z).gate i = .inp i := Mux.input_gate (P.S z) hin
  have h := P.known f c hk
  rwa [he] at h

theorem feed_copy (hi : i < channels (P.W z) (P.N z) + channels (P.W z) (P.N z)) :
    P.Answers f c z ((P.prefixDag z).size+i) (.bin .or (P.bridge z i) (P.bridge z i)) := by
  have hs : i < (P.tail z).size := by rw [tail, Last.size]; omega
  have he : (P.tail z).gate i = .inp i := Last.input_gate hi
  have h := P.suffix f c hs
  rwa [he] at h

theorem value_known (hp : p < channels (P.W z) (P.N z)) :
    Linked.Known P.shape z (port (P.M z) (P.W z) (P.N z) (P.S z) p) := by
  have pos : 0 < Graph.size P.shape z := Sharing.slots_pos _
  rw [port, SeriesDag.Encoded.values_eq]
  exact .inl (.inr (Graph.inside (S := P.shape) (z := z) hp
    (show Graph.size P.shape z - 1 < Graph.size P.shape z by omega)))

/-- Every core gate covered by the existing program now has both
    parent words in the *absolute* numbering of the twice-spliced graph. -/
theorem core_bin (hi : Linked.Known P.shape z i) (hg : (P.middle z).gate i = .bin op l r) :
    P.Answers f c z ((P.first z).size+i) (.bin op ((P.first z).size+l) ((P.first z).size+r)) := by
  have h := P.known f c hi
  rwa [hg] at h

theorem tail_bin (hi : i < (P.tail z).size) (hg : (P.tail z).gate i = .bin op l r) :
    P.Answers f c z ((P.prefixDag z).size+i)
      (.bin op ((P.prefixDag z).size+l) ((P.prefixDag z).size+r)) := by
  have h := P.suffix f c hi
  rwa [hg] at h

#print axioms Answers.parents
#print axioms linked_spec
#print axioms known
#print axioms suffix
#print axioms data_copy
#print axioms feed_copy
#print axioms value_known
#print axioms core_bin
#print axioms tail_bin

end CCV.NamedCursor.Plan
