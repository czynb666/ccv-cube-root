import CCV.MixedOut.Build
import CCV.MixedOut.Bounds
import CCV.MixedOut.Mask
import CCV.MixedSchedule.BitAnswer

namespace CCV.MixedOut

open MixedSchedule Sharing
open MixedInput (inputs)
open Encoding.Extra.Mixed (Data)

variable {P m a n z d p : Nat} {v : Trace} {ρ : Env} {panel : RowLayout.Grid} {src : Bus}
    {b : Data m P (a+1)} {t : Tick P (a+1)} {w : Output (a+1)}

def checkedB (P a : Nat) (panel : RowLayout.Grid) (src : Bus) : Build (Output (a+1)) :=
  seqB (outputB P a panel src) (maskB P)

theorem checked_spec {f : Tape P (a+1)} (hn : 3 ≤ a+1) (ht : CorrectTick hn t)
    (hy : Route.PanelWires v ρ z d b panel) (hf : Route.TapeWires v ρ z d f src)
    (he : MixedInput.ok b = true → f = frame hn t b (stages P)) :
    Spec v z (checkedB P a panel src) (totalN P (a+1) + maskN P (a+1))
      (OutputWires v ρ (z+(totalN P (a+1) + maskN P (a+1))) (d+totalD P (a+1)+1) b) := by
  rw [checkedB, ← Nat.add_assoc z]
  exact Spec.seq (execute_spec hn ht hy hf he) fun _ => mask_spec

theorem physical_spec (hn : 3 ≤ a+1) (ht : CorrectTick hn t)
    (hy : Route.PanelWires v ρ z d b panel)
    (hf : Route.TapeWires v ρ z d (physical hn t b (stages P)) src) :
    Spec v z (checkedB P a panel src) (totalN P (a+1) + maskN P (a+1))
      (OutputWires v ρ (z+(totalN P (a+1) + maskN P (a+1))) (d+totalD P (a+1)+1) b) :=
  checked_spec hn ht hy hf fun ha => physical_eq hn t ha _

theorem OutputWires.oneHot_eq (h : OutputWires v ρ z d b w) (hn : 3 ≤ a+1)
    (ht : CorrectTick hn t) (hp : p < 2*P) (u : Model.Val (a+1)) :
    v.val (w.line p u) = oneHot hn t b p u := by
  rw [(h.line p hp u).eval, Words.Expr.eval]
  exact Bool.eq_iff_iff.mpr ((answer_iff b p u).trans (oneHot_iff hn ht b p u).symm)

theorem checked_budget (m P n : Nat) :
    let L := inputs m P n
    totalN P n + maskN P n ≤ (L+2)^30 ∧ totalD P n + 1 ≤ 501 * Replay.sizeBits L ^ 2 := by
  intro L
  have h := Bounds.input_lower m P n
  have hm : maskN P n ≤ (L+2)^2 := by
    rw [maskN, Nat.mul_assoc, Nat.mul_comm P, Nat.pow_two]
    apply Nat.mul_le_mul (by omega)
    rw [Nat.add_mul n 5] at h
    rw [Nat.add_mul n 4]
    omega
  have ht : maskN P n ≤ (L+2)^29 := Nat.le_trans hm (Nat.pow_le_pow_right (by omega) (by decide))
  have hc : totalN P n ≤ (L+2)^29 := cost_le ..
  have hd : totalD P n ≤ 500 * Replay.sizeBits L ^ 2 := depth_le ..
  have hp : 0 < Replay.sizeBits L ^ 2 := Nat.pow_pos (Nat.succ_pos _)
  rw [Nat.pow_succ _ 29]
  exact ⟨Nat.le_trans (by omega) (Nat.mul_le_mul_left _ (by omega : 2 ≤ L+2)), by omega⟩

#print axioms checked_spec
#print axioms physical_spec
#print axioms OutputWires.oneHot_eq
#print axioms checked_budget

end CCV.MixedOut
