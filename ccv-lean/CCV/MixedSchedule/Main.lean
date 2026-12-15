import CCV.MixedSchedule.BitAnswer
import CCV.MixedSchedule.Resources

namespace CCV.MixedSchedule

open Encoding.Extra.Mixed Model Spin
open MixedInput (inputs assembled ok)

variable {P a m N : Nat}

/-- All numerical properties used by a downstream pass follow from a
    successful front-end check. The initial bits are gate evaluations. -/
theorem fixed_clock (hn : 3 ≤ a+1) {t : Tick P (a+1)} (ht : CorrectTick hn t)
    (b : Data m P (a+1)) (ha : ok b = true) :
    let rs := assembled b
    rs.length ≤ pad P ∧
    Slots.Mix.Schedule hn rs (degree P (a+1)) (grid P (a+1)) (stages P) ∧
    load (Startup.delivered hn b) = Slots.Mix.initial hn rs (grid P (a+1)) ∧
    ∀ j, j ≤ stages P →
      let f := physical hn t b j
      let y := load f
      y = trajectory hn P rs j ∧ AtStage hn P j rs y ∧
      (∀ i, Congruence.OnGrid (bits P (a+1)) (Coordinates.decode (y i))) ∧
      (∀ i, ∀ c : Fin (a+1), let A := Coordinates.decode (y i)
        Series.Fits (bits P (a+1)) (stages P + 4) A.a ∧
        Series.Fits (bits P (a+1)) (stages P + 4) (A.z c)) ∧
      (∀ i, rs.length ≤ i → y i = Coordinates.encode (scalar 0)) ∧
      (∀ i, i < rs.length → Accurate hn (Slots.Mix.exactAt hn (Slots.Mix.scale j) rs i)
          (Coordinates.decode (y i))) ∧
      (∀ (i : Fin (pad P)) (c : Fin (a+1)),
        Words.sval (Encoding.Extra.extend f) (width P (a+1)) (laneWord i c) =
          Series.encode (bits P (a+1)) (component (y i) c)) := by
  refine ⟨row_capacity ha, front_schedule hn ha, Startup.initial hn ha, ?_⟩
  intro j hj
  rw [physical_eq hn t ha]
  exact ⟨old_eq hn ht ha hj, old_stage hn ht ha hj, fun i => received_grid _ i,
    old_fits hn ht ha hj, fun _ hi => old_outside hn ht ha hj hi,
    fun _ hi => old_precise hn ht ha hj hi, old_word hn t b j⟩

/-- Simultaneous terminal specification for arbitrary bit strings. -/
theorem end_to_end {t : Tick P N} (ht : Certified N t) (m : Nat) (xs : List Bool) :
    let y := evaluateWith m P N t xs
    (y = none ↔ xs.length ≠ inputs m P N ∨
      (MixedInput.circuit m P N).eval xs (MixedInput.flag m P N) = false) ∧
    (y = (parseBits m P N xs).bind fun ds =>
      (run (MixedInput.assignment m xs) (List.ofFn ds)).map Store.out) ∧
    (∀ p u, answerBit m P N t xs p u = true ↔ y.bind (fun f => f p) = some u) :=
  ⟨reject_iff .., evaluateWith_eq ht m xs, bit_agrees ht m xs⟩

#print axioms schedule
#print axioms iterate_inverse
#print axioms iterate_accurate
#print axioms iterate_component_fits
#print axioms save_load
#print axioms Boot.generated_eq
#print axioms Boot.size_poly
#print axioms Startup.initial
#print axioms fixed_clock
#print axioms frame_zero
#print axioms Readout.decoder_eval
#print axioms Readout.decoder_depth
#print axioms terminal_eq
#print axioms end_to_end
#print axioms replace_advance
#print axioms replace_bit
#print axioms evaluate_iff
#print axioms answerBit_iff
#print axioms reject_iff
#print axioms Bounds.stages_cube
#print axioms Bounds.nonempty
#print axioms Bounds.zero_unbounded
#print axioms Bounds.Budget.addresses
#print axioms Bounds.dense_layout
#print axioms Route.all_spec
#print axioms Loop.graph_spec
#print axioms Loop.read_iff
#print axioms Loop.active_size
#print axioms Loop.graph_poly
#print axioms Loop.depth_budget

end CCV.MixedSchedule
