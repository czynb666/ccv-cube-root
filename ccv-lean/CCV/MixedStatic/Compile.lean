import CCV.MixedStatic.Queries
import CCV.MixedStatic.Budget
import CCV.MixedStatic.Address
import CCV.MixedProbe.Probe
import CCV.MixedSchedule.Outputs

namespace CCV.MixedStatic
open Sharing Words MixedSchedule MixedClear MixedSeries
open Encoding.Extra.Mixed (Data)
open MixedInput (inputs height assembled ok)
open MixedSchedule.Route (PanelWires)
open MixedBridge (precision)

variable {m P k j z d : Nat} {v : Trace} {b : Data m P (k+1)}
  {raw : Bus} {panel : RowLayout.Grid}

/-- Nonuniform branch literals are computed from the shape, stage, address and
    selector branch labels. Only the raw and panel wires select a real branch. -/
def bitB (m P k j : Nat) (raw : Bus) (panel : RowLayout.Grid) (p : Nat) (F : Field)
    (den : Bool) (l : Nat) : Build Nat :=
  MixedProbe.probeB m P (rowIndex P k p) (F.probe k) (Fin.last k)
    (query P k j p F den l) raw panel

def entryB (m P k j : Nat) (raw : Bus) (panel : RowLayout.Grid) (p : Nat) (F : Field) :=
  pairBitsB (precision P k) (MixedProbe.cost m P (k+1)) (bitB m P k j raw panel p F)

def staticB (m P k j : Nat) (raw : Bus) (panel : RowLayout.Grid) : Build (System Port) :=
  if P = 0 then emptyTableB
  else tableB (variables P (k+1)) (entryN m P k) (entryB m P k j raw panel)

def entryPorts (m P k z : Nat) : Port :=
  let N := MixedProbe.cost m P (k+1)
  let h := height m P (k+1)
  ⟨fun l => root (z+l*N) h, fun l => root (z+(precision P k+2)*N+l*N) h⟩

/-- Closed address map. In particular it is independent even of the stage. -/
def staticPorts (m P k z : Nat) : System Port :=
  let zero : Port := ⟨fun _ => z, fun l => if l = 0 then z+1 else z⟩
  if P = 0 then constantSystem zero
  else
    let n := variables P (k+1)
    let e := entryN m P k
    let atCol := fun p r => entryPorts m P k (z+2+p*((n+1)*e)+r*e)
    ⟨fun p => atCol p 0, fun p r => atCol p (r+1), fun _ _ _ => zero⟩

theorem entry_layout (m P k j z : Nat) (raw : Bus) (panel : RowLayout.Grid) (p : Nat) (F : Field) :
    (entryB m P k j raw panel p F z).size = entryN m P k ∧
    (entryB m P k j raw panel p F z).out = entryPorts m P k z := ⟨rfl,rfl⟩

theorem static_size (m P k j z : Nat) (raw : Bus) (panel : RowLayout.Grid) :
    (staticB m P k j raw panel z).size = staticN m P k := by
  rw [staticB, staticN]
  split <;> rfl

theorem static_out (m P k j z : Nat) (raw : Bus) (panel : RowLayout.Grid) :
    (staticB m P k j raw panel z).out = staticPorts m P k z := by
  unfold staticB staticPorts
  split <;> rfl

theorem bit_spec (hb : ok b = true) (hr : Rep v b.env z d (inputs m P (k+1)) raw Expr.var)
    (hp : PanelWires v b.env z d b panel) (j p : Nat) (F : Field) (den : Bool) (l : Nat) :
    Spec v z (bitB m P k j raw panel p F den l) (MixedProbe.cost m P (k+1)) fun a =>
      Bit v b.env (z+MixedProbe.cost m P (k+1)) (d+MixedProbe.delay m P (k+1)) a
        (.lit (digit (precision P k) (F.read (staticSystem P k j (assembled b)) p) den l)) := by
  rw [← query_eq]
  exact MixedProbe.probe_spec hb (query_local P k j p F den l) hr hp _

theorem entry_spec (hb : ok b = true) (hj : j ≤ stages P)
    (hr : Rep v b.env z d (inputs m P (k+1)) raw Expr.var)
    (hp : PanelWires v b.env z d b panel) (p : Nat) (F : Field) :
    Spec v z (entryB m P k j raw panel p F) (entryN m P k) fun a =>
      Entry v b.env (z+entryN m P k) (d+MixedProbe.delay m P (k+1)) (precision P k) a
        (F.read (staticSystem P k j (assembled b)) p) := by
  obtain ⟨hpos,hsmall⟩ := field_bounds (MixedInput.accepted hb).2.1 hj (assembled b) p F
  refine pairBits_spec hpos hsmall ?_
  intro den l _ a ha
  exact bit_spec hb (hr.mono ha (Nat.le_refl d)) (hp.mono ha (Nat.le_refl d)) j p F den l

theorem static_spec (hb : ok b = true) (hj : j ≤ stages P)
    (hr : Rep v b.env z d (inputs m P (k+1)) raw Expr.var)
    (hp : PanelWires v b.env z d b panel) :
    Spec v z (staticB m P k j raw panel) (staticN m P k) fun out =>
      Inputs v b.env (z+staticN m P k) (d+staticD m P k) (variables P (k+1)) (precision P k)
        out (staticSystem P k j (assembled b)) := by
  rw [staticB, staticN, staticD]
  split
  · subst P
    rw [show assembled b = [] by simp [assembled], staticSystem_nil]
    exact emptyTable_spec
  · refine table_spec staticSystem_Q_zero ?_
    intro i _ F a ha
    exact entry_spec hb hj (hr.mono ha (Nat.le_refl d)) (hp.mono ha (Nat.le_refl d)) i F

#print axioms entry_layout
#print axioms static_size
#print axioms static_out
#print axioms bit_spec
#print axioms entry_spec
#print axioms static_spec

end CCV.MixedStatic
