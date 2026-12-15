import CCV.MixedStatic.Locality
import CCV.MixedStatic.Static
import CCV.MixedStatic.Table
import CCV.MixedProbe.Base

namespace CCV.MixedStatic
open MixedCoefficients MixedSeries MixedSchedule
open MixedBridge (precision)
open Slots.Mix (Node)

variable {k P j : Nat}

def rowIndex (P k p : Nat) := p % (pad P * (k+1)) / (k+1)

/-- Both probe positions are fixed before the header, parents or table are read. -/
def rowTest (k B j w t i c : Nat) (F : Field) (den : Bool) (l : Nat) : MixedProbe.Test k :=
  fun q => digit B (F.pick (staticRow j w t i c q)) den l

theorem rowTest_local (k B j w t i c : Nat) (F : Field) (den : Bool) (l : Nat) :
    MixedProbe.Locality (F.probe k) (Fin.last k) (rowTest k B j w t i c F den l) := by
  intro a τ σ hx hy
  exact congrArg (fun x => digit B x den l) (perm_fraction F j w t i c a τ σ hx hy)

def query (P k j p : Nat) (F : Field) (den : Bool) (l : Nat) : MixedProbe.Test k :=
  MixedTensor.onFlat (pad P) k (fun t i c =>
    rowTest k (precision P k) j (pad P) t i c F den l) p

theorem query_local (P k j p : Nat) (F : Field) (den : Bool) (l : Nat) :
    MixedProbe.Locality (F.probe k) (Fin.last k) (query P k j p F den l) := by
  unfold query MixedTensor.onFlat
  exact rowTest_local k (precision P k) j (pad P) _ _ _ F den l

theorem query_eq (P k j p : Nat) (F : Field) (den : Bool) (l : Nat) (rs : List (Node (k+1))) :
    query P k j p F den l rs[rowIndex P k p]? =
      digit (precision P k) (F.read (staticSystem P k j rs) p) den l := by
  cases F <;> rfl

theorem field_bounds (hn : 3 ≤ k+1) (hj : j ≤ stages P) (rs : List (Node (k+1)))
    (p : Nat) (F : Field) :
    let x := F.read (staticSystem P k j rs) p
    0 < x.den ∧ MixedBridge.ShortEntry (precision P k) x := by
  have h := staticSystem_good hn hj rs (fun _ => (0, fun _ => 0)) p
  cases F with
  | u => exact ⟨h.u.rep.1, h.u.small⟩
  | A r => exact ⟨(h.A r).rep.1, (h.A r).small⟩
  | Q r s => exact ⟨(h.Q r s).rep.1, (h.Q r s).small⟩

theorem staticSystem_nil (P k j : Nat) :
    staticSystem P k j [] = constantSystem fzero := by
  simp [staticSystem, MixedTensor.onFlat, staticRow, stripInv, row, constantSystem]

#print axioms rowTest_local
#print axioms query_local
#print axioms query_eq
#print axioms field_bounds
#print axioms staticSystem_nil

end CCV.MixedStatic
