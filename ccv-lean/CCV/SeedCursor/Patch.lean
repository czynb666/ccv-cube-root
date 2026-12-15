import CCV.RowCursor.Code
import CCV.BuildCursor.Core

namespace CCV.SeedCursor
open BuildCursor RowCursor IndexExpr

/- Height-zero registers are single slots; their physical numbering is the identity.
   The independent `cut` below still clips references to the original input tape. -/
private def direct : Sharing.Layers := ⟨0, 0, 0, fun _ _ => .lit false⟩

private theorem direct_wire : direct.wire direct.inputs id = id := by
  funext j
  simp [Sharing.Layers.wire, direct, Sharing.root, Sharing.slots]

def patchWord (s cells cut : E) (f : E → Term 1) : Plan Wire := fun b =>
  ⟨s*cells, b.wk + .var 0*cells.wk + (cells.wk-1), fun j r =>
    (f (j/cells)).code 0 1 cut cells (b + j/cells*cells) (j%cells) r⟩

theorem patchWord_models {z i h : Nat} (s cells cut : E) (f : E → Term 1) (X : Words.Word)
    (hc : val z i cells = Sharing.slots h)
    (hf : ∀ t, Encoding.Circuit.clip (val z i cut) ((f t).eval z (arg i)) = X (val z i t)) :
    Models z i (BusOK z i) (patchWord s cells cut f)
      (Sharing.patches (val z i s) h X id) := by
  intro b
  refine ⟨congrArg (val z i s * ·) hc, ?_, ?_⟩
  · intro j
    change wireVal z i b.wk j + j * wireVal z i cells.wk j + (wireVal z i cells.wk j - 1) = _
    rw [wk, wk, hc]; rfl
  intro j r hi _
  have e := (f (j/cells)).spec 0 1 cut cells (b+j/cells*cells) (j%cells) r direct hi rfl rfl hc
  rw [direct_wire, hf] at e
  change (patchWord s cells cut f b |>.emit j r).Spec z i
    (Sharing.slot id h (X (val z i j / Sharing.slots h))
      (val z i b + val z i j / Sharing.slots h * Sharing.slots h) (val z i j % Sharing.slots h))
  rw [← hc]
  exact e

#print axioms patchWord_models

end CCV.SeedCursor
