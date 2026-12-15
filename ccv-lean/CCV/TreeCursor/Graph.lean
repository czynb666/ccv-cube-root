import CCV.TreeCursor.Dispatch
import CCV.TreeCursor.Straight
import CCV.IndexExpr.Shape

namespace CCV.TreeCursor.Graph
open Registers Replay Sharing IndexExpr SeriesDag
open CCV.IndexExpr.Shape (dim)

variable (S : IndexExpr.Shape)

/-- The physical prefix uses the canonical width when there are no records. -/
def front : TreeCursor.Shape := ⟨Rows.field S.w S.n, S.n, S.m⟩
def present (z p : Nat) := Encoded.present (dim S.w z) (dim S.n z) (dim S.m z) p

def Covered (z i : Nat) : Prop := (front S).Known z i ∨ S.known z i
def program (rest : GateExpr 1) := (front S).attach (Patch.straight (S.program rest))

private theorem val_eq (e : Expr 0) (z : Nat) : TreeCursor.Shape.value e z = dim e z :=
  congrArg (fun x => e.eval z x) (funext fun j => Fin.elim0 j)

theorem width (z : Nat) : (front S).W z = RowLayout.field (dim S.w z) (dim S.n z) :=
  (val_eq (Rows.field S.w S.n) z).trans (Rows.eval_field S.w S.n z (fun _ => 0))

theorem records (z : Nat) : (front S).N z = dim S.n z := val_eq S.n z
theorem external (z : Nat) : (front S).M z = dim S.m z := val_eq S.m z

theorem circuit (z : Nat) : (front S).original z (dim S.cap z) =
    RowLayout.circuit (dim S.w z) (dim S.n z) (dim S.m z) (dim S.cap z) := by
  rw [TreeCursor.Shape.original, width, records, external]
  rfl

variable {S} {z i p : Nat}

theorem front_gate (h : (front S).Known z i) :
    (S.family z).gate i = ((front S).original z (dim S.cap z)).gate i := by
  let C := RowLayout.circuit (dim S.w z) (dim S.n z) (dim S.m z) (dim S.cap z)
  have lt : i < C.size := by
    unfold C
    rw [← circuit]
    exact h.lt
  rw [circuit]
  exact extend_gate_old C (Encoded.suffixB (dim S.w z) (dim S.n z) (dim S.m z) (dim S.cap z)
    C.size) lt

theorem present_front (hp : p < 2 * dim S.n z) : (front S).Known z (present S z p) := by
  have h : p < 2 * (front S).N z := by rwa [records]
  have hq : 0 < RowLayout.pitch ((front S).N z) :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) (RowLayout.pitch_bounds _).1
  have e := (front S).port_root z h hq
  rw [width, records, external] at e
  exact e

theorem front_lt (h : (front S).Known z i) : i < (S.family z).size := by
  rw [IndexExpr.Shape.family, (Encoded.graph_size _ _ _ _).2, ← circuit]
  exact Nat.lt_of_lt_of_le h.lt (Nat.le_add_right _ _)

theorem spec (rest : GateExpr 1) (hi : i < (S.family z).size)
    (hr : ¬ Covered S z i → rest.eval z (arg i) = (S.family z).gate i) :
    (program S rest).Matches z i ((S.family z).gate i) := by
  apply TreeCursor.Shape.attach_matches (s := front S) (rest := Patch.straight (S.program rest)) rfl
  · intro h
    rw [front_gate h]
    exact h.matches (dim S.cap z)
  · intro hf
    have eq := S.program_eq rest hi (fun hm => hr (fun e => hm (e.resolve_left hf)))
    rw [← eq]
    exact Patch.straight_matches ..

theorem runs (rest : GateExpr 1) (hi : i < (S.family z).size) (h : Covered S z i) :
    let a := program S rest
    GateRuns a.gen (parameter z) (a.exponent S.degree * sizeBits z) (a.budget S.degree * sizeBits z)
      i ((S.family z).gate i) :=
  (spec rest hi (fun hn => False.elim (hn h))).runs (Nat.lt_of_lt_of_le hi (S.gates z))

/-- Both absolute addresses, one finite generator, all three queries. This
    asserts the physical descriptors, not evaluation of their fan-in cones. -/
theorem pair_runs (rest : GateExpr 1) (hp : p < 2 * dim S.n z) :
    let a := program S rest
    let query := fun i => GateRuns a.gen (parameter z) (a.exponent S.degree * sizeBits z)
      (a.budget S.degree * sizeBits z) i ((S.family z).gate i)
    query (present S z p) ∧ query (S.value z p) :=
  ⟨runs rest (front_lt (present_front hp)) (.inl (present_front hp)),
    runs rest (S.value_lt hp) (.inr (Mux.known_value ..))⟩

/-- `rest` is a fixed expression and must still cover all unhandled IDs. -/
theorem uniform_of_rest (S : IndexExpr.Shape) (rest : GateExpr 1)
    (hr : ∀ z i, i < (S.family z).size → ¬ Covered S z i →
      rest.eval z (arg i) = (S.family z).gate i) :
    let a := program S rest
    LogUniform a.gen S.family (a.exponent S.degree) (a.budget S.degree) :=
  (program S rest).uniform S.degree S.gates S.inputs_le (fun z i hi => spec rest hi (hr z i hi))

#print axioms circuit
#print axioms front_gate
#print axioms present_front
#print axioms spec
#print axioms runs
#print axioms pair_runs
#print axioms uniform_of_rest

end CCV.TreeCursor.Graph
