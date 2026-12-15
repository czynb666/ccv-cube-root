import CCV.MixedOut.Padding
import CCV.MixedOut.JoinedRead

namespace CCV.MixedOut

open MixedSchedule Sharing
open MixedInput (inputs)
open Encoding.Extra.Mixed (Data)

variable {m P a z d : Nat} {v : Trace} {ρ : Env} {panel : RowLayout.Grid} {src : Bus}
    {b : Data m P (a+1)} {f : Tape P (a+1)}

/-- The builder receives dimensions and wire numbers only. For every
    supplied final frame its unmasked one-hot bits agree with `terminal`,
    without assuming success or correctness of the iteration. -/
theorem terminal_budget (hn : 3 ≤ a+1) (t : Tick P (a+1))
    (hy : Route.PanelWires v ρ z d b panel)
    (hf : Route.TapeWires v ρ z d (frame hn t b (stages P)) src) :
    let L := inputs m P (a+1)
    let c := outputB P a panel src
    (c z).size ≤ (L+2)^29 ∧ Spec v z c (totalN P (a+1))
      (ArchiveWires v ρ (z+totalN P (a+1)) (d+500*Replay.sizeBits L^2) P
        (MixedInput.ok b) (terminal hn t b)) := by
  have hd := Nat.add_le_add_left (depth_le m P (a+1)) d
  refine ⟨Nat.le_trans (Nat.le_of_eq (output_size ..)) (cost_le ..),?_⟩
  apply (terminal_spec hn t hy hf).map
  exact fun _ h => ⟨h.flag.mono (Nat.le_refl _) hd,fun p hp => (h.port p hp).mono (Nat.le_refl _) hd⟩

/-- Physical value pins with rejection masking. Matching on real rows is
    enough; neither unused rows nor rejected inputs have a data promise. -/
theorem accepted_budget (hn : 3 ≤ a+1) (hy : Route.PanelWires v ρ z d b panel)
    (hf : Route.TapeWires v ρ z d f src) (he : MixedInput.ok b = true → SameRows b f (target hn b)) :
    let L := inputs m P (a+1)
    let count := totalN P (a+1) + maskN P (a+1)
    count ≤ (L+2)^30 ∧ Spec v z (checkedB P a panel src) count
      (OutputWires v ρ (z+count) (d+501*Replay.sizeBits L^2) b) := by
  obtain ⟨hs,hd⟩ := checked_budget m P (a+1)
  have h := Nat.add_le_add_left hd d
  rw [← Nat.add_assoc d] at h
  refine ⟨hs,(real_rows_spec hn hy hf he).map ?_⟩
  exact fun _ hw => ⟨hw.raw.mono (Nat.le_refl _) h,
    fun p hp u => (hw.line p hp u).mono (Nat.le_refl _) h⟩

/-- Concrete layered graph: the tape suffix is input data, not part of the
    wiring. This conclusion includes rejected descriptions and empty inputs. -/
theorem layered_reports (hn : 3 ≤ a+1) (b : Data m P (a+1)) :
    let C := Standalone.layered m P a
    let xs := Standalone.pins b (target hn b)
    Reports (dagTrace C xs) b.env C.size (Standalone.delay m P (a+1)) b (Standalone.outlets m P a) :=
  atTape_reports hn (Loop.tick_ok hn P) (fun ha => (frame_eq hn (Loop.tick_ok hn P) ha (Nat.le_refl _)).symm)
    (Standalone.layered_spec b (target hn b))

#print axioms emit_spec
#print axioms compare_spec
#print axioms checks_spec
#print axioms decode_spec
#print axioms tail_spec
#print axioms output_spec
#print axioms terminal_budget
#print axioms accepted_budget
#print axioms physical_spec
#print axioms OutputWires.oneHot_eq
#print axioms PortWires.one_hot
#print axioms Reports.consumed
#print axioms Reports.padding
#print axioms Reports.read
#print axioms SameRows.read
#print axioms Standalone.graph_spec
#print axioms Standalone.terminal_eq
#print axioms Standalone.layered_budget
#print axioms layered_reports
#print axioms Joined.graph_spec
#print axioms Joined.polynomial
#print axioms Joined.layered_depth
#print axioms Joined.solve_eq
#print axioms Joined.answerBit_eq

end CCV.MixedOut
