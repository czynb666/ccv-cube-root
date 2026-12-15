import CCV.Congruence.Solve
import CCV.Series.Scaled

namespace CCV.Congruence

open CCV.Ball CCV.Spin CCV.Model
open CCV.Spin.Coordinates (decode)
open CCV.Lift.Mixed (net)
open Params (bits stages)

variable {m n p i j : Nat}

private theorem grid_sum {z : Z n} (h : ∀ k, Series.Grid p (z k)) : Series.Grid p (Four.sum z) := by
  unfold Four.sum
  induction List.finRange n with
  | nil => exact Series.grid_zero _
  | cons i is ih => exact (h i).add ih

private theorem grid_decode (z : Int) : Series.Grid p (Grid.decode (2^p) z) := by
  apply Series.grid_iff.mpr
  exact ⟨z, by rw [Grid.decode, Rat.natCast_pow, Rat.natCast_ofNat]⟩

def OnGrid (p : Nat) (A : Mat n) := Series.Grid p A.a ∧ ∀ k, Series.Grid p (A.z k)

/-- Reconstructing the omitted coordinate introduces no new denominator. -/
theorem rounded_grid (p : Nat) (A : Mat (m+1)) : OnGrid p (Grid.rounded (2^p) A) := by
  let z : Z (m+1) := fun k => if h : k.val < m then
    Grid.decode (2^p) ((Grid.store (2^p) A).2 ⟨k.val, h⟩) else 0
  have hz (k : Fin (m+1)) : Series.Grid p (z k) := by
    unfold z; split
    · exact grid_decode _
    · exact Series.grid_zero _
  refine ⟨grid_decode (Grid.store (2^p) A).1, ?_⟩
  intro k
  change Series.Grid p (z k - Four.spike (Fin.last m) (Four.sum z) k)
  apply (hz k).sub
  unfold Four.spike; split
  · exact grid_sum hz
  · exact Series.grid_zero _

variable (hn : 3 ≤ m+1) {x : Nat → Bool} {gs : List (Gate (m+1))} {s : Store (Val (m+1))}

theorem state_grid (x : Nat → Bool) (gs : List (Gate (m+1))) (j i : Nat) :
    OnGrid (bits gs) (decode (state hn x gs j i)) := by
  cases j with
  | zero =>
    rw [state]
    unfold start
    rw [Coordinates.recover (Grid.rounded_centered ..)]
    exact rounded_grid _ _
  | succ j =>
    rw [state, Slots.Mix.advance, Slots.Table.next_eq]
    exact rounded_grid _ _

/-- The center chain is available at every stage, even at the final scale;
    it improves the range obtained just from the previous rounding step. -/
theorem state_window (ok : run x gs = some s) (hj : j ≤ stages gs)
    (hi : i < (net x gs).rows.length) :
    Window (tensorRep hn) (3*2^(stages gs+2)) (decode (state hn x gs j i)) := by
  have t := iteration hn ok hj
  have b := t.budget
  have hs := (t.common hi).center.sound b.pos b.err b.depth
  rw [Slots.Mix.saved hn _ _ _ t.topo hi] at hs
  have hl := (rate_bounds .center b.pos b.err b.depth).1
  have hx := t.spectra i hi
  exact ⟨Sandwich.endpoint_lower hs b.pos hl hx.1, Sandwich.endpoint_upper hs b.pos hl hx.2⟩

theorem state_inverse (ok : run x gs = some s) (hj : j ≤ stages gs)
    (hi : i < (net x gs).rows.length) :
    let A := decode (state hn x gs j i)
    let T := tensorRep hn
    T.PD A ∧ InvPair (T.op A) (T.op (inv A)) ∧ Window T (3*2^(stages gs+2)) (inv A) := by
  have hw := state_window hn ok hj hi
  have hp : (0 : Rat) < 3*2^(stages gs+2) := Rat.mul_pos (by decide) (Rat.pow_pos (by decide))
  exact ⟨hw.pd hp, (tensorRep hn).inv_pair_of_pd (hw.pd hp), hw.inverse hp⟩

/-- Reversible signed storage for the scalar and every vector coordinate,
    including the reconstructed one: B+h+6 bits at denominator 2^B. -/
theorem state_fits (ok : run x gs = some s) (hj : j ≤ stages gs)
    (hi : i < (net x gs).rows.length) (k : Fin (m+1)) :
    let A := decode (state hn x gs j i)
    Series.Fits (bits gs) (stages gs+4) A.a ∧ Series.Fits (bits gs) (stages gs+4) (A.z k) := by
  let A := decode (state hn x gs j i)
  have w := state_window hn ok hj hi
  have pd := (state_inverse hn ok hj hi).1
  have cap : (3 : Rat)*2^(stages gs+2) ≤ 2^(stages gs+4) := by
    have : (0 : Rat) < 2^(stages gs+2) := Rat.pow_pos (by decide)
    rw [Rat.pow_succ _ (stages gs+3), Rat.pow_succ _ (stages gs+2)]; grind
  have he : Err (2^(stages gs+4)) ((tensorRep hn).op A) := by
    constructor <;> intro v
    · have hp := (tensorRep hn).pd_psd pd v
      have := Rat.mul_nonneg (Rat.pow_nonneg (n := stages gs+4) (show (0 : Rat) ≤ 2 by decide))
        (N_nonneg v)
      unfold A; grind
    · exact Rat.le_trans (w.upper v) (Rat.mul_le_mul_of_nonneg_right cap (N_nonneg v))
  have h := (tensorRep hn).coordinate_bound (by omega) (Coordinates.centered _) he k
  have hg := state_grid hn x gs j i
  exact ⟨hg.1.fits h.1, (hg.2 k).fits h.2⟩

#print axioms rounded_grid
#print axioms state_grid
#print axioms state_window
#print axioms state_inverse
#print axioms state_fits

end CCV.Congruence
