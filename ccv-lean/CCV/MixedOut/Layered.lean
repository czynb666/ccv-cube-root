import CCV.MixedOut.Concrete
import CCV.BooleanGraph

namespace CCV.MixedOut

open Sharing MixedSchedule
open BooleanGraph (pin_spec bounded bounded_depth)
open Encoding.Extra.Mixed (Data)
open MixedInput (inputs)

variable {m P n a d : Nat} {D : Replay.Dag} {xs : List Bool} {ρ : Env}

def Archive.remap (r : Archive n) (f : Nat → Nat) : Archive n where
  flag := f r.flag
  row p := ⟨fun k => f ((r.row p).kind k), fun u => f ((r.row p).value u)⟩

theorem layer_bit {i : Nat} {e : Words.Expr} (h : Bit (dagTrace D xs) ρ D.size d i e) :
    Bit (dagTrace (bounded D d) xs) ρ (bounded D d).size d (BooleanGraph.pin D d i) e := by
  obtain ⟨hi,he⟩ := pin_spec D h.lt h.depth
  exact ⟨hi,(he xs).trans h.eval,bounded_depth D hi⟩

theorem ArchiveWires.layer {ok : Bool} {y : Nat → Option (Model.Val n)} {r : Archive n}
    (h : ArchiveWires (dagTrace D xs) ρ D.size d P ok y r) :
    ArchiveWires (dagTrace (bounded D d) xs) ρ (bounded D d).size d P ok y
      (r.remap (BooleanGraph.pin D d)) := by
  refine ⟨layer_bit h.flag,?_⟩
  intro p hp
  have hr := h.port p hp
  exact ⟨fun k => layer_bit (hr.kind k),fun u => layer_bit (hr.value u)⟩

namespace Standalone

/-- In this version even gates not on a path to an output are shallow. -/
def layered (m P a : Nat) := bounded (graph m P a) (delay m P (a+1))
def outlets (m P a : Nat) := (ports m P a).remap (BooleanGraph.pin (graph m P a) (delay m P (a+1)))

theorem layered_spec (b : Data m P (a+1)) (f : Tape P (a+1)) :
    let C := layered m P a
    ArchiveWires (dagTrace C (pins b f)) b.env C.size (delay m P (a+1)) P
      (MixedInput.ok b) (atTape b f) (outlets m P a) :=
  (graph_spec b f).2.2.2.layer

private theorem copies {s : Nat} (hd : d ≤ 1652 * Replay.sizeBits s ^ 2) :
    BooleanGraph.height D d + 1 ≤ (s+2)^13 := by
  have hw : Replay.sizeBits s ≤ s+2 := (Nat.log2_lt (by omega : s+2 ≠ 0)).mpr Nat.lt_two_pow_self
  have hu := Nat.le_trans hd (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw 2))
  have hg : 1653 ≤ (s+2)^11 := Nat.le_trans (by decide : 1653 ≤ 2^11)
    (Nat.pow_le_pow_left (by omega) _)
  have hh : BooleanGraph.height D d ≤ d := Nat.min_le_left _ _
  have hp : 0 < (s+2)^2 := Nat.pow_pos (by omega)
  rw [show 13 = 11+2 from rfl, Nat.pow_add]
  exact Nat.le_trans (by omega) (Nat.mul_le_mul_right _ hg)

set_option exponentiation.threshold 640 in
theorem layered_budget (m P a : Nat) :
    let D := layered m P a
    let L := inputs m P (a+1)
    D.inputs = arity m P (a+1) ∧ D.size ≤ (L+2)^627 ∧
      ∀ i, i < D.size → D.depth i ≤ 1652 * Replay.sizeBits L^2 := by
  intro D L
  have hd := latency_le m P (a+1)
  refine ⟨rfl,?_,fun _ hi => Nat.le_trans (bounded_depth (graph m P a) hi) hd⟩
  have hs : (graph m P a).size ≤ (L+2)^614 :=
    (resources (⟨fun _ => false⟩ : Data m P (a+1)) (fun _ => false)).2.1
  rw [show 627 = 13+614 from rfl, Nat.pow_add]
  exact Nat.mul_le_mul (copies (D := graph m P a) hd) hs

#print axioms ArchiveWires.layer
#print axioms layered_spec
#print axioms layered_budget

end Standalone
end CCV.MixedOut
