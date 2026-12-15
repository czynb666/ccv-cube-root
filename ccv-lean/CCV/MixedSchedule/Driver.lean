import CCV.MixedSchedule.Steps
import CCV.MixedSchedule.Schedule
import CCV.MixedSchedule.BootRoute

namespace CCV.MixedSchedule

open Encoding.Extra.Mixed
open Model Spin
open MixedInput (ok records assembled accepted assembled_eq)

variable {P a m j i : Nat} (hn : 3 ≤ a+1) {b : Data m P (a+1)}
    {t : Tick P (a+1)}

/-- The state exchanged between stages is a single fixed-length bit tape. -/
def frame (t : Tick P (a+1)) (b : Data m P (a+1)) (j : Nat) : Tape P (a+1) :=
  clock t (assembled b) (send (Boot.bank hn b)) j

def old (t : Tick P (a+1)) (b : Data m P (a+1)) (j : Nat) : State a :=
  load (frame hn t b j)

theorem row_capacity (ha : ok b = true) : (assembled b).length ≤ pad P := by
  obtain ⟨h,_,hw⟩ := accepted ha
  rw [assembled_eq h hw]
  exact rows_le_pad b.input List.length_ofFn

theorem accepted_run (ha : ok b = true) :
    ∃ s, run b.input (List.ofFn (records b)) = some s :=
  (wellTyped_iff_run b.input _).mp (accepted ha).2.2

theorem front_schedule (ha : ok b = true) :
    Slots.Mix.Schedule hn (assembled b) (degree P (a+1)) (grid P (a+1)) (stages P) := by
  obtain ⟨s,hs⟩ := accepted_run ha
  obtain ⟨h,_,hw⟩ := accepted ha
  rw [assembled_eq h hw]
  exact schedule hn List.length_ofFn hs

theorem front_fits (ha : ok b = true) (hj : j ≤ stages P) (hi : i < (assembled b).length) :
    ValidCell P (trajectory hn P (assembled b) j i) := by
  obtain ⟨s,hs⟩ := accepted_run ha
  obtain ⟨h,_,hw⟩ := accepted ha
  rw [assembled_eq h hw] at hi ⊢
  exact iterate_component_fits hn List.length_ofFn hs hj hi

theorem boot_send (ha : ok b = true) :
    send (Boot.bank hn b) = save P (trajectory hn P (assembled b) 0) := by
  obtain ⟨s,hs⟩ := accepted_run ha
  obtain ⟨h,_,hw⟩ := accepted ha
  rw [Boot.bank_eq hn b ha, assembled_eq h hw, save]
  apply congrArg send
  funext i
  rw [snapshot, trajectory, iterate_boot hn P hs]
  rfl

theorem boot_receive (ha : ok b = true) :
    receive (Boot.bank hn b) = Slots.Mix.initial hn (assembled b) (grid P (a+1)) := by
  have h := congrArg load (boot_send hn ha)
  rw [trajectory_load (row_capacity ha) (fun i hi => front_fits hn ha (Nat.zero_le _) hi),
    load, take_send] at h
  exact h

theorem frame_eq (ht : CorrectTick hn t) (ha : ok b = true) (hj : j ≤ stages P) :
    frame hn t b j = save P (trajectory hn P (assembled b) j) :=
  clock_eq ht (row_capacity ha) (front_schedule hn ha) (fun _ hk _ hi => front_fits hn ha hk hi)
    (boot_send hn ha) hj

theorem old_eq (ht : CorrectTick hn t) (ha : ok b = true) (hj : j ≤ stages P) :
    old hn t b j = trajectory hn P (assembled b) j := by
  rw [old, frame_eq hn ht ha hj]
  exact trajectory_load (row_capacity ha) (fun _ hi => front_fits hn ha hj hi)

theorem old_stage (ht : CorrectTick hn t) (ha : ok b = true) (hj : j ≤ stages P) :
    AtStage hn P j (assembled b) (old hn t b j) := by
  rw [old_eq hn ht ha hj]
  exact (front_schedule hn ha).stage hj

theorem old_outside (ht : CorrectTick hn t) (ha : ok b = true) (hj : j ≤ stages P)
    (hi : (assembled b).length ≤ i) : old hn t b j i = Coordinates.encode (scalar 0) := by
  rw [old_eq hn ht ha hj]
  exact iterate_outside hn _ _ _ hi

theorem frame_zero (ht : CorrectTick hn t) (ha : ok b = true) (hj : j ≤ stages P)
    {i : Fin (pad P)} (hi : (assembled b).length ≤ i.val)
    (c : Fin (a+1)) (d : Fin (width P (a+1))) : frame hn t b j (pin i c d) = false := by
  rw [frame_eq hn ht ha hj, save, send_pin, trajectory, snapshot_outside _ _ _ _ hi]
  simp

theorem old_word (t : Tick P (a+1)) (b : Data m P (a+1)) (j : Nat) (i : Fin (pad P))
    (c : Fin (a+1)) :
    Words.sval (Encoding.Extra.extend (frame hn t b j)) (width P (a+1)) (laneWord i c) =
      Series.encode (bits P (a+1)) (component (old hn t b j i) c) := load_word ..

theorem old_fits (ht : CorrectTick hn t) (ha : ok b = true) (hj : j ≤ stages P)
    (i : Nat) (c : Fin (a+1)) :
    let A := Coordinates.decode (old hn t b j i)
    Series.Fits (bits P (a+1)) (stages P + 4) A.a ∧
      Series.Fits (bits P (a+1)) (stages P + 4) (A.z c) := by
  by_cases hi : i < (assembled b).length
  · have h := old_stage hn ht ha hj
    exact fits_of_window hn (received_grid _ _) (stage_window h hi) c
  · rw [old_outside hn ht ha hj (Nat.le_of_not_lt hi), Coordinates.recover (centered_scalar 0)]
    have hz := valid_zero P a 0
    rw [component_zero] at hz
    exact ⟨hz,hz⟩

theorem old_precise (ht : CorrectTick hn t) (ha : ok b = true) (hj : j ≤ stages P)
    (hi : i < (assembled b).length) :
    Accurate hn (Slots.Mix.exactAt hn (Slots.Mix.scale j) (assembled b) i)
      (Coordinates.decode (old hn t b j i)) := by
  obtain ⟨s,hs⟩ := accepted_run ha
  obtain ⟨h,_,hw⟩ := accepted ha
  rw [old_eq hn ht ha hj]
  rw [assembled_eq h hw] at hi ⊢
  rw [Congruence.slots_value hn hs _ hi]
  exact iterate_accurate hn List.length_ofFn hs hj hi

#print axioms front_schedule
#print axioms boot_send
#print axioms boot_receive
#print axioms frame_eq
#print axioms old_eq
#print axioms old_stage
#print axioms frame_zero
#print axioms old_word
#print axioms old_fits
#print axioms old_precise

end CCV.MixedSchedule
