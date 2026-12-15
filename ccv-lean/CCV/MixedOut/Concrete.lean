import CCV.MixedOut.Standalone

namespace CCV.MixedOut.Standalone

open MixedSchedule Sharing
open MixedInput (inputs)
open Encoding.Extra.Mixed (Data execute)

variable {m P n a : Nat}

theorem suffix_le (m P n : Nat) : suffix P n ≤ (inputs m P n+2)^23 := by
  rw [suffix]
  split
  · exact Nat.zero_le _
  next h =>
    have hb := (Bounds.nonempty m n (Nat.pos_of_ne_zero h)).2.2.bank.poly
    exact Nat.le_trans (Nat.le_add_right _ 2) hb

set_option exponentiation.threshold 640 in
theorem allocation (m P n : Nat) : arity m P n + gates m P n ≤ (inputs m P n+2)^614 := by
  have h : 0 < inputs m P n + 2 := Nat.succ_pos _
  have h1 := Nat.le_trans (suffix_le m P n) (Nat.pow_le_pow_right h (by decide : 23 ≤ 612))
  have h2 := Nat.le_trans (cost_le m P n) (Nat.pow_le_pow_right h (by decide : 29 ≤ 612))
  have h3 := MixedInput.budget_poly m P n
  have h4 : 4 ≤ (inputs m P n+2)^2 := Nat.pow_le_pow_left (by omega : 2 ≤ inputs m P n+2) 2
  rw [show 614 = 612+2 from rfl, Nat.pow_add, arity, gates]
  exact Nat.le_trans (by omega) (Nat.mul_le_mul_left _ h4)

theorem latency_le (m P n : Nat) : delay m P n ≤ 1652 * Replay.sizeBits (inputs m P n)^2 := by
  have := MixedInput.latency_le m P n
  have := depth_le m P n
  unfold delay; omega

set_option exponentiation.threshold 640 in
/-- No assumptions on the program bits or on the signed words. The size
    includes every input gate, the front panel, selectors and all decoders. -/
theorem resources (b : Data m P (a+1)) (f : Tape P (a+1)) :
    let D := graph m P a
    let L := inputs m P (a+1)
    D.inputs = (pins b f).length ∧ D.size ≤ (L+2)^614 ∧
      ArchiveWires (dagTrace D (pins b f)) b.env D.size (1652 * Replay.sizeBits L^2)
        P (MixedInput.ok b) (atTape b f) (ports m P a) := by
  obtain ⟨hs,_,_,hr⟩ := graph_spec b f
  have hd := latency_le m P (a+1)
  exact ⟨(pins_length b f).symm, Nat.le_trans (Nat.le_of_eq hs) (allocation ..),
    hr.flag.mono (Nat.le_refl _) hd, fun p hp => (hr.port p hp).mono (Nat.le_refl _) hd⟩

private theorem dag_value (D : Replay.Dag) (xs : List Bool) : D.eval xs = (dagTrace D xs).val := rfl

theorem terminal_eq (hn : 3 ≤ a+1) (t : Tick P (a+1)) (b : Data m P (a+1)) :
    let xs := pins b (frame hn t b (stages P))
    (ports m P a).read P ((graph m P a).eval xs) = terminal hn t b := by
  intro xs
  rw [dag_value]
  exact ArchiveWires.terminal (hn := hn) (t := t) (b := b)
    (graph_spec b (frame hn t b (stages P))).2.2.2

/-- The tape may be unrelated to the trajectory if the front panel rejects. -/
theorem result_eq (hn : 3 ≤ a+1) {t : Tick P (a+1)} (ht : CorrectTick hn t)
    (b : Data m P (a+1)) (f : Tape P (a+1))
    (he : MixedInput.ok b = true → f = frame hn t b (stages P)) :
    (ports m P a).result P ((graph m P a).eval (pins b f)) = (execute b).map Model.Store.out := by
  rw [dag_value]
  exact (atTape_reports hn ht he (graph_spec b f).2.2.2).read

#print axioms allocation
#print axioms latency_le
#print axioms resources
#print axioms terminal_eq
#print axioms result_eq

end CCV.MixedOut.Standalone
