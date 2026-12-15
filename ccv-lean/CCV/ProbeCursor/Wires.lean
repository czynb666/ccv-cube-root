import CCV.MixedCursor.Parts
import CCV.MixedRoots.Front
import CCV.ProbeCursor.Route
import CCV.ProbeCursor.Key

namespace CCV.ProbeCursor
open IndexExpr BuildCursor MixedCursor

set_option autoImplicit false

def parent (P k : E) (c : Column) : E :=
  let first := match c with | .A r | .Q r _ => r
  first % (Route.padded P * (k+1)) / (k+1)

def cells (m P k : E) :=
  (MixedRoots.Front.patchSlots (.ofExpr m) (.ofExpr P) (.ofExpr (k+1))).term

def raw (m P k : E) := PanelCursor.inputs m P (k+1)

def cables (m P k : E) (p : Panel) (j : E) : E :=
  let u := j - raw m P k
  let pitch := PanelCursor.pitch P
  .iteLt j (raw m P k) j (p (u/pitch) (u%pitch))

def wires (m P k : E) (p : Panel) (a : E → E) (j : E) : E :=
  let start := spanE m P (k+1)
  .iteLt j start (cables m P k p j) (a (j-start))

variable {z i : Nat} {p : Panel} {Q : RowLayout.Grid} {a : E → E} {A : Sharing.Bus}

theorem eval_parent (P k : E) (c : Column) : val z i (parent P k c) =
    (c.eval z i).parent (MixedSchedule.pad (val z i P)) (val z i k) := by
  have h (r : E) := congrArg (fun w => val z i r % (w*(val z i k+1)) / (val z i k+1))
    (Route.eval_padded P z (arg i))
  cases c <;> exact h _

theorem eval_cells (m P k : E) : val z i (cells m P k) =
    Sharing.slots (MixedInput.height (val z i m) (val z i P) (val z i k+1)) :=
  (MixedRoots.Front.patchSlots (.ofExpr m) (.ofExpr P) (.ofExpr (k+1))).spec z (arg i)

theorem cables_ok (m P k : E) (hp : PanelOK z i p Q) :
    Table z i (PinOK z i) (cables m P k p)
      (MixedProbe.cables (val z i m) (val z i P) (val z i k+1) id Q) := by
  intro j
  let u := j-raw m P k
  let pitch := PanelCursor.pitch P
  change (if val z i j < MixedInput.inputs (val z i m) (val z i P) (val z i k+1)
    then val z i j else val z i (p (u/pitch) (u%pitch))) = _
  rw [MixedProbe.cables]
  split
  · rfl
  · exact hp (u/pitch) (u%pitch)

theorem wires_ok (m P k : E) (hp : PanelOK z i p Q) (ha : Table z i (PinOK z i) a A) :
    Table z i (PinOK z i) (wires m P k p a)
      (MixedDigits.Dictionary.wires (val z i m) (val z i P) (val z i k+1) id Q A) := by
  intro j
  change (if val z i j < MixedProbe.span (val z i m) (val z i P) (val z i k+1)
    then val z i (cables m P k p j) else val z i (a (j-spanE m P (k+1)))) = _
  rw [MixedDigits.Dictionary.wires]
  split
  · exact cables_ok m P k hp j
  · exact ha (j-spanE m P (k+1))

theorem cables_raw (m P N : Nat) (Q : RowLayout.Grid) (t : Nat) (ht : t < MixedInput.inputs m P N) :
    MixedProbe.cables m P N id Q t = t := by rw [MixedProbe.cables, ite_eq_left ht]; rfl

theorem wires_raw (m P N : Nat) (Q : RowLayout.Grid) (A : Sharing.Bus) (t : Nat)
    (ht : t < MixedInput.inputs m P N) : MixedDigits.Dictionary.wires m P N id Q A t = t := by
  have hl : t < MixedProbe.span m P N := Nat.lt_of_lt_of_le ht (Nat.le_add_right ..)
  rw [MixedDigits.Dictionary.wires, ite_eq_left hl, cables_raw _ _ _ _ _ ht]

#print axioms eval_parent
#print axioms eval_cells
#print axioms cables_ok
#print axioms wires_ok
end CCV.ProbeCursor
