import CCV.MuxCursor.Graph
import CCV.MuxCursor.Select
import CCV.TreeCursor.Graph

namespace CCV.MuxCursor.Graph
open Registers Replay Sharing IndexExpr RowLayout
open CCV.IndexExpr.Shape (dim)
open CCV.TreeCursor.Graph (front)

variable (S : Shape)

/-- Attach only the output interval. Outside it, `rest` receives the
    original absolute query, including addresses beyond this DAG. -/
def attach (rest : Code) : Code := Code.select (owns S) (program S) rest

def Covered (z i : Nat) : Prop := (front S).Known z i ∨ InMux S z i

def assemble (rest : Code) : Code :=
  Code.select (front S).owns (Code.ofPatch (front S).route S.degree) (attach S rest)

def ofExpr (rest : GateExpr 1) : Code := Code.ofPatch (TreeCursor.Patch.straight rest) S.degree

variable {S} {z i p q j : Nat} {g : Gate}

theorem attach_spec (rest : Code)
    (inside : InMux S z i → (S.family z).gate i = g)
    (outside : ¬ InMux S z i → rest.Spec z i g) : (attach S rest).Spec z i g := by
  apply Code.select_spec
  split
  · rename_i h
    rw [owns_iff] at h
    rw [← inside h]
    exact spec h
  · rename_i h; exact outside (fun e => h ((owns_iff S z i).mpr e))

theorem attach_packRuns (S : Shape) (rest : Code) (z : Nat) :
    let a := attach S rest
    Tail S z a.gen (a.width z) (a.space z) := by
  apply (tail_iff S z _ _ _).mpr
  intro i hi
  exact (attach_spec rest (fun _ => rfl) (fun hn => False.elim (hn hi))).runs

theorem Covered.lt (h : Covered S z i) : i < (S.family z).size :=
  h.elim TreeCursor.Graph.front_lt And.right

/-- The input prefix and every previously covered mux slot are retained. -/
theorem previous (hi : i < (S.family z).size) (h : TreeCursor.Graph.Covered S z i) :
    Covered S z i := by
  rcases h with hf | hin | ⟨lo, _⟩
  · exact .inl hf
  · refine .inl (.inl ?_)
    change i < inputs ((front S).W z) ((front S).N z) ((front S).M z)
    rw [TreeCursor.Graph.width, TreeCursor.Graph.records, TreeCursor.Graph.external, field_inputs]
    exact hin
  · exact .inr ⟨lo, hi⟩

theorem assemble_spec (rest : Code) (hi : i < (S.family z).size)
    (hr : ¬ Covered S z i → rest.Spec z i ((S.family z).gate i)) :
    (assemble S rest).Spec z i ((S.family z).gate i) := by
  apply Code.select_spec
  split
  · rename_i h
    rw [TreeCursor.Shape.owns_iff] at h
    rw [TreeCursor.Graph.front_gate h]
    exact Code.patch_spec (h.matches _) (Nat.lt_of_lt_of_le hi (S.gates z))
  · rename_i hf
    rw [TreeCursor.Shape.owns_iff] at hf
    exact attach_spec rest (fun _ => rfl) (fun hm => hr (fun e => hm (e.resolve_left hf)))

theorem Covered.spec (h : Covered S z i) (rest : Code) :
    (assemble S rest).Spec z i ((S.family z).gate i) :=
  assemble_spec rest h.lt (fun hn => False.elim (hn h))

theorem Covered.runs (h : Covered S z i) (rest : Code) :
    let a := assemble S rest
    GateRuns a.gen (parameter z) (a.width z) (a.space z) i ((S.family z).gate i) :=
  (h.spec rest).runs

theorem assemble_packRuns (S : Shape) (rest : Code) (z : Nat) :
    let a := assemble S rest
    Tail S z a.gen (a.width z) (a.space z) :=
  (tail_iff S z _ _ _).mpr (fun _ hi => Covered.runs (.inr hi) rest)

def address (S : Shape) (z p q : Nat) :=
  portBus (dim S.n z) (terminal (dim S.w z) (dim S.n z) (dim S.m z)) p q

theorem address_covered (hp : p < 2*dim S.n z) (hq : q < 1+Series.rounds (11*dim S.n z)) :
    Covered S z (address S z p q) := by
  have hn : p < 2*(front S).N z := by rwa [TreeCursor.Graph.records]
  have hb : q < pitch ((front S).N z) := by
    rw [TreeCursor.Graph.records]
    exact Nat.lt_trans hq (pitch_bounds _).2.1
  have e := (front S).port_root z hn hb
  rw [TreeCursor.Graph.width, TreeCursor.Graph.records, TreeCursor.Graph.external] at e
  exact .inl e

/-- No hypothesis on `rest`. The same fixed program answers the entire
    physical port bus (including presence) and the complete output patch. -/
theorem port_runs (rest : Code) (hp : p < 2*dim S.n z) :
    let a := assemble S rest
    let query := fun i => GateRuns a.gen (parameter z) (a.width z) (a.space z) i ((S.family z).gate i)
    (∀ q, q < 1+Series.rounds (11*dim S.n z) → query (address S z p q)) ∧
    (∀ j, j < size S z → query (idAt S z p j)) ∧ query (S.value z p) := by
  have pos : 0 < size S z := slots_pos _
  have atRoot := inside hp (show size S z - 1 < size S z by omega)
  exact ⟨fun _ hq => (address_covered hp hq).runs rest,
    fun _ hj => Covered.runs (.inr (inside hp hj)) rest, Covered.runs (.inr atRoot) rest⟩

theorem uniform_of_code (S : Shape) (rest : Code)
    (hr : ∀ z i, i < (S.family z).size → ¬ Covered S z i → rest.Spec z i ((S.family z).gate i)) :
    let a := assemble S rest
    LogUniform a.gen S.family a.exponent a.budget := by
  have h : S.degree ≤ (assemble S rest).radius :=
    Nat.le_trans ((plan S).radius_le S.degree)
      (Nat.le_trans (Code.select_left (owns S) (program S) rest) (Code.select_right ..))
  exact (assemble S rest).uniform S.degree h S.gates S.inputs_le
    (fun z i hi => assemble_spec rest hi (hr z i hi))

/-- Only a mathematical gate equality on the complement is required in
    the straight-line case. No time, space or execution oracle is assumed. -/
theorem uniform_of_rest (S : Shape) (rest : GateExpr 1)
    (hr : ∀ z i, i < (S.family z).size → ¬ Covered S z i →
      rest.eval z (arg i) = (S.family z).gate i) :
    let a := assemble S (ofExpr S rest)
    LogUniform a.gen S.family a.exponent a.budget := by
  apply uniform_of_code
  intro z i hi hn
  rw [← hr z i hi hn]
  exact Code.patch_spec (TreeCursor.Patch.straight_matches ..) (Nat.lt_of_lt_of_le hi (S.gates z))

#print axioms attach_packRuns
#print axioms previous
#print axioms assemble_spec
#print axioms Covered.runs
#print axioms assemble_packRuns
#print axioms port_runs
#print axioms uniform_of_code
#print axioms uniform_of_rest

end CCV.MuxCursor.Graph
