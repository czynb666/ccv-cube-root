import CCV.MixedDigits.Compile
import CCV.MixedInput.Front

namespace CCV.MixedDigits
open Sharing Words MixedSeries MixedClear
open MixedStatic (staticSystem staticSystem_nil staticSystem_Q_zero tableB tableN emptyTableB
  emptyTable_spec table_spec Field address address_bit)
open MixedSchedule (variables stages)
open MixedCoefficients.Ports (scaleD)
open MixedInput (ok assembled inputs latency)
open MixedBridge (precision)
open Encoding.Extra.Mixed (Data)

variable {m P k j z d W : Nat} {v : Trace} {b : Data m P (k+1)}
  {raw : Bus} {panel : RowLayout.Grid}

def work (P k j : Nat) := precision P k + Term.limit (k+1) j levels

def bodyB (m P k j W : Nat) (raw : Bus) (panel : RowLayout.Grid) : Build (System Port) :=
  seqB (bankB W (k+1) j) fun a =>
  tableB (variables P (k+1)) (fieldN m P k W) (fieldB m P k W raw panel a)

def bodyN (m P k j W : Nat) := bankN W j + tableN (variables P (k+1)) (fieldN m P k W)
def bodyD (m P k j W : Nat) := scaleD j + fieldD m P k W

theorem body_spec (hb : ok b = true) (hj : j ≤ stages P)
    (hw : Term.limit (k+1) j levels ≤ W) (hB : precision P k ≤ W)
    (hr : Rep v b.env z d (inputs m P (k+1)) raw Expr.var)
    (hp : MixedSchedule.Route.PanelWires v b.env z d b panel) :
    Spec v z (bodyB m P k j W raw panel) (bodyN m P k j W) (fun r =>
      Inputs v b.env (z+bodyN m P k j W) (d+bodyD m P k j W) (variables P (k+1)) (precision P k)
        r (staticSystem P k j (assembled b))) := by
  rw [bodyB, bodyN, bodyD, ← Nat.add_assoc z, ← Nat.add_assoc d]
  refine Spec.seq (bank_spec (ρ := b.env) (Nat.le_trans (Term.limit_base ..) hw)) ?_
  intro a ha
  refine table_spec staticSystem_Q_zero ?_
  intro p _ F s hs
  have hz := Nat.le_trans (Nat.le_add_right z (bankN W j)) hs
  exact field_spec hb hj (hr.mono hz (Nat.le_add_right ..)) (hp.mono hz (Nat.le_add_right ..))
    (ha.mono hs (Nat.le_add_left ..)) hw hB p F

/-- An empty description never needs gates proportional to the atom count. -/
def generate (m P k j : Nat) (raw : Bus) (panel : RowLayout.Grid) :=
  if P = 0 then emptyTableB else bodyB m P k j (work P k j) raw panel

def gates (m P k j : Nat) := if P = 0 then 2 else bodyN m P k j (work P k j)
def delay (m P k j : Nat) := if P = 0 then 0 else bodyD m P k j (work P k j)

theorem generate_spec (hb : ok b = true) (hj : j ≤ stages P)
    (hr : Rep v b.env z d (inputs m P (k+1)) raw Expr.var)
    (hp : MixedSchedule.Route.PanelWires v b.env z d b panel) :
    Spec v z (generate m P k j raw panel) (gates m P k j) (fun r =>
      Inputs v b.env (z+gates m P k j) (d+delay m P k j) (variables P (k+1)) (precision P k)
        r (staticSystem P k j (assembled b))) := by
  rw [generate, gates, delay]
  split
  · subst P
    rw [show assembled b = [] by simp [assembled], staticSystem_nil]
    exact emptyTable_spec
  · exact body_spec hb hj (Nat.le_add_left ..) (Nat.le_add_right ..) hr hp

def program (m P k j : Nat) (raw : Bus) : Build (System Port) :=
  seqB (MixedInput.frontB m P (k+1) raw) (generate m P k j raw)

def totalN (m P k j : Nat) := MixedInput.cost m P (k+1) + gates m P k j
def totalD (m P k j : Nat) := latency m P (k+1) + delay m P k j

theorem program_spec (hb : ok b = true) (hj : j ≤ stages P)
    (hr : Rep v b.env z d (inputs m P (k+1)) raw Expr.var) :
    Spec v z (program m P k j raw) (totalN m P k j) (fun r =>
      Inputs v b.env (z+totalN m P k j) (d+totalD m P k j) (variables P (k+1)) (precision P k)
        r (staticSystem P k j (assembled b))) := by
  rw [program, totalN, totalD, ← Nat.add_assoc z, ← Nat.add_assoc d]
  refine Spec.seq (MixedInput.front_spec (b := b) hr) ?_
  intro panel hp
  exact generate_spec hb hj (hr.mono (Nat.le_add_right ..) (Nat.le_add_right ..)) hp

def graph (m P k j : Nat) := fromInputs (inputs m P (k+1)) (program m P k j id)
def ports (m P k j : Nat) := (program m P k j id (inputs m P (k+1))).out

theorem graph_size (m P k j : Nat) :
    (graph m P k j).size = inputs m P (k+1) + totalN m P k j := by
  rw [graph, fromInputs, compile, extend_size, program, totalN]
  have h (s) (r : RowLayout.Grid) : (generate m P k j id r s).size = gates m P k j := by
    rw [generate, gates]
    split
    · rfl
    · rw [bodyB, seqB, bodyN]
      simp only [bank_size, MixedStatic.table_size]
  simp only [seqB, h]
  rfl

theorem graph_spec (hb : ok b = true) (hj : j ≤ stages P) :
    let C := graph m P k j
    let L := inputs m P (k+1)
    let r := program m P k j id L
    Safe L r ∧ (∀ i, i < totalN m P k j → C.gate (L+i) = r.gate i) ∧
    Inputs (dagTrace C (List.ofFn b.bits)) b.env C.size (totalD m P k j) (variables P (k+1))
      (precision P k) (ports m P k j) (staticSystem P k j (assembled b)) := by
  intro C L r
  have hr := inputs_rep L (program m P k j id) (List.ofFn b.bits)
  rw [MixedInput.input_eq] at hr
  obtain ⟨hs,hv,hg,ho⟩ := compile_spec (d := inputsDag L) (p := program m P k j id)
    (x := List.ofFn b.bits) (program_spec hb hj hr)
  rw [Nat.zero_add] at ho
  exact ⟨hv, hg, ho.mono (Nat.le_of_eq hs.symm) (Nat.le_refl _)⟩

theorem graph_bit (hb : ok b = true) (hj : j ≤ stages P) {p l : Nat} {F : Field}
    (hp : p < variables P (k+1)) (hf : F.InRange (variables P (k+1)))
    (den : Bool) (hl : l < precision P k + 2) :
    let C := graph m P k j
    let a := address (ports m P k j) p F den l
    a < C.size ∧ C.depth a ≤ totalD m P k j ∧
    C.eval (List.ofFn b.bits) a = MixedStatic.digit (precision P k)
      (F.read (staticSystem P k j (assembled b)) p) den l := by
  have h := address_bit (graph_spec hb hj).2.2 hp hf den hl
  exact ⟨h.lt,h.depth,h.eval⟩

#print axioms generate_spec
#print axioms program_spec
#print axioms graph_size
#print axioms graph_spec
#print axioms graph_bit
end CCV.MixedDigits
