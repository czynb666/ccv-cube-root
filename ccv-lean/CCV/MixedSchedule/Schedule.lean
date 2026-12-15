import CCV.MixedSchedule.ScheduleCore

namespace CCV.MixedSchedule

open Ball Spin Model
open Spin.Coordinates (decode encode)
open Lift.Mixed (net)
open Slots.Mix (Node iterate)
open CCV.Congruence (OnGrid tensorRep Window)

variable {P a i j : Nat} (hn : 3 ≤ a+1)

/-- Grid membership is unconditional, including the last vector coordinate. -/
theorem iterate_grid (P : Nat) (rs : List (Node (a+1))) (j i : Nat) :
    OnGrid (bits P (a+1)) (decode (iterate hn rs (degree P (a+1)) (grid P (a+1)) j i)) := by
  cases j with
  | zero =>
    rw [iterate, Slots.Mix.initial, Coordinates.recover (Grid.rounded_centered ..)]
    exact Congruence.rounded_grid _ _
  | succ j =>
    rw [iterate, Slots.Mix.advance, Slots.Table.next_eq]
    exact Congruence.rounded_grid _ _

theorem fits_of_window {p h : Nat} {u : Coordinates.Data a}
    (hg : OnGrid p (decode u)) (hw : Window (tensorRep hn) (3*2^(h+2)) (decode u))
    (k : Fin (a+1)) :
    Series.Fits p (h+4) (decode u).a ∧ Series.Fits p (h+4) ((decode u).z k) := by
  have hp : (0 : Rat) < 2^(h+2) := Rat.pow_pos (by decide)
  have hc : (3 : Rat)*2^(h+2) ≤ 2^(h+4) := by
    rw [Rat.pow_succ _ (h+3), Rat.pow_succ _ (h+2)]; grind
  have he : Err (2^(h+4)) ((tensorRep hn).op (decode u)) := by
    constructor <;> intro v
    · have := (tensorRep hn).pd_psd (hw.pd (Rat.mul_pos (by decide) hp)) v
      have := Rat.mul_nonneg (Rat.pow_nonneg (n := h+4) (show (0 : Rat) ≤ 2 by decide))
        (N_nonneg v)
      grind
    · exact Rat.le_trans (hw.upper v) (Rat.mul_le_mul_of_nonneg_right hc (N_nonneg v))
  have hb := (tensorRep hn).coordinate_bound (by omega) (Coordinates.centered u) he k
  exact ⟨hg.1.fits hb.1, (hg.2 k).fits hb.2⟩

variable {x : Nat → Bool} {gs : List (Gate (a+1))} {s : Store (Val (a+1))}

/-- Signed storage for each real row and every vector entry, including the last
one reconstructed by centering. -/
theorem iterate_fits (hlen : gs.length = P) (ok : run x gs = some s) (hj : j ≤ stages P)
    (hi : i < (net x gs).rows.length) (k : Fin (a+1)) :
    let A := decode (iterate hn (net x gs).rows (degree P (a+1)) (grid P (a+1)) j i)
    Series.Fits (bits P (a+1)) (stages P + 4) A.a ∧
      Series.Fits (bits P (a+1)) (stages P + 4) (A.z k) :=
  fits_of_window hn (iterate_grid hn P _ j i) (iterate_window hn hlen ok hj hi) k

theorem component_fits {p e : Nat} {u : Coordinates.Data a}
    (hf : ∀ k, Series.Fits p e (decode u).a ∧ Series.Fits p e ((decode u).z k))
    (c : Fin (a+1)) : Series.Fits p e (component u c) := by
  cases c using Fin.cases with
  | zero => exact (hf 0).1
  | succ k =>
    have h := (hf k.castSucc).2
    change Series.Fits p e ((encode (decode u)).2 k) at h
    simpa only [Coordinates.encode_decode, component, Fin.cases_succ] using h

theorem iterate_component_fits (hlen : gs.length = P) (ok : run x gs = some s)
    (hj : j ≤ stages P) (hi : i < (net x gs).rows.length) (c : Fin (a+1)) :
    Series.Fits (bits P (a+1)) (stages P + 4)
      (component (iterate hn (net x gs).rows (degree P (a+1)) (grid P (a+1)) j i) c) :=
  component_fits (iterate_fits hn hlen ok hj hi) c

#print axioms iterate_grid
#print axioms fits_of_window
#print axioms iterate_fits
#print axioms component_fits
#print axioms iterate_component_fits

end CCV.MixedSchedule
