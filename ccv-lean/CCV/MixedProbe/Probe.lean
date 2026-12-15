import CCV.MixedProbe.Formula
import CCV.MixedProbe.Wires

namespace CCV.MixedProbe

open Words Sharing Encoding.Extra.Mixed
open MixedInput (inputs height assembled ok)
open MixedSchedule.Route (PanelWires)

variable {k m n z d : Nat} {x y : Fin (k+1)} {f : Test k}
    {v : Trace} {b : Data m n (k+1)} {raw : Bus} {panel : RowLayout.Grid}

/-- A relocatable bit patch. Its construction uses dimensions and wire numbers,
    never the assignment, a decoded gate, or the contents of a panel wire. -/
def probeB (m n i : Nat) (x y : Fin (k+1)) (f : Test k) (raw : Bus) (panel : RowLayout.Grid) :
    Build Nat :=
  wired m n (k+1) (height m n (k+1)) raw panel (formula m n i x y f)

theorem probe_size (m n i : Nat) (x y : Fin (k+1)) (f : Test k) (raw : Bus)
    (panel : RowLayout.Grid) (z : Nat) :
    (probeB m n i x y f raw panel z).size = cost m n (k+1) := rfl

theorem probe_out (m n i : Nat) (x y : Fin (k+1)) (f : Test k) (raw : Bus)
    (panel : RowLayout.Grid) (z : Nat) :
    (probeB m n i x y f raw panel z).out = root z (height m n (k+1)) := rfl

/-- In particular a rejected description does not block allocation or later wiring. -/
theorem probe_total (hr : Rep v b.env z d (inputs m n (k+1)) raw Expr.var)
    (hp : PanelWires v b.env z d b panel) (i : Nat) (x y : Fin (k+1)) (f : Test k) :
    Spec v z (probeB m n i x y f raw panel) (cost m n (k+1)) fun a =>
      ∃ c, Bit v b.env (z+cost m n (k+1)) (d+delay m n (k+1)) a (.lit c) ∧
        (ok b = true → Locality x y f → c = f (assembled b)[i]?) := by
  apply (wired_total hr hp (formula_depth m n i x y f)).map
  rintro a ⟨ρ,hρ,ha⟩
  refine ⟨_, ?_, fun hb hf => formula_eval hρ hb hf i⟩
  rw [delay, ← Nat.add_assoc d]
  exact ha

theorem probe_spec (hb : ok b = true) (hf : Locality x y f)
    (hr : Rep v b.env z d (inputs m n (k+1)) raw Expr.var)
    (hp : PanelWires v b.env z d b panel) (i : Nat) :
    Spec v z (probeB m n i x y f raw panel) (cost m n (k+1)) fun a =>
      Bit v b.env (z+cost m n (k+1)) (d+delay m n (k+1)) a (.lit (f (assembled b)[i]?)) := by
  apply (probe_total hr hp i x y f).map
  rintro a ⟨c, ha, he⟩
  rwa [he hb hf] at ha

#print axioms probe_size
#print axioms probe_out
#print axioms probe_total
#print axioms probe_spec

end CCV.MixedProbe
