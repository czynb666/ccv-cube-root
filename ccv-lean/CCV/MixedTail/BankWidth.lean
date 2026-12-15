import CCV.MixedBridge.Bank
import CCV.MixedSchedule.Schedule

namespace CCV.MixedTail
open MixedSchedule Spin Slots Ball
open MixedBridge (digits words words_exact entries coefficients lane code_eq empty_digits)

variable {P k i j : Nat} {hn : 3 ≤ k+1} {rs : List (Mix.Node (k+1))}
  {f : Tape P (k+1)}

/-- The rounded endpoint is positive and bounded by `4D`, which is exactly
    the magnitude allowance of the next bank, without using a later stage. -/
theorem valid_reference (hs : AtStage hn P j rs (load f)) (hi : i < rs.length) :
    ValidCell P (reference hn P j rs (load f) i) := by
  let a := reference hn P j rs (load f) i
  have h := hs.rounded hi
  have he : Err (2^(stages P+4)) ((Mix.rep hn).op (Coordinates.decode a)) := by
    constructor
    · intro x
      have hz := (Mix.rep hn).pd_psd (h.pd hs.budget.pos) x
      apply Rat.le_trans _ hz
      have hp := Rat.mul_nonneg (Rat.pow_nonneg (n := stages P+4) (show (0 : Rat) ≤ 2 by decide))
        (N_nonneg x)
      rw [Rat.neg_mul]
      grind
    · have cap : (2 : Rat)^(stages P+4) = 4*2^(stages P+2) := by
        rw [Rat.pow_succ _ (stages P+3), Rat.pow_succ _ (stages P+2)]; grind
      rw [cap]
      exact h.upper
  have hg : Congruence.OnGrid (bits P (k+1)) (Coordinates.decode a) := by
    unfold a reference Mix.advance
    rw [Table.next_eq]
    exact Congruence.rounded_grid _ _
  apply component_fits
  intro c
  have hb := (Mix.rep hn).coordinate_bound (by omega) (Coordinates.centered a) he c
  exact ⟨hg.1.fits hb.1, (hg.2 c).fits hb.2⟩

private theorem encode_round (P : Nat) (A : Mat (k+1)) (c : Fin (k+1)) :
    Series.encode (bits P (k+1)) (component (Coordinates.encode (Grid.rounded (grid P (k+1)) A)) c) =
      Grid.code (grid P (k+1)) (MixedTensor.coord A c.val) := by
  have eq (x : Rat) : Series.encode (bits P (k+1))
      (Grid.decode (grid P (k+1)) (Grid.code (grid P (k+1)) x)) = Grid.code (grid P (k+1)) x := by
    rw [Grid.decode,grid,Rat.natCast_pow,Rat.natCast_ofNat]
    exact encode_decoded _ _
  cases c using Fin.cases with
  | zero => exact eq A.a
  | succ t =>
    rw [Fin.val_succ,MixedTensor.coord,dite_eq_left t.isLt]
    simp only [component, Fin.cases_succ, Coordinates.encode]
    rw [Grid.rounded_coord _ A t.castSucc t.isLt]
    exact eq _

/-- The untruncated integer, not merely its residue modulo the bank radix. -/
theorem digits_fit (hj : j ≤ stages P) (hp : rs.length ≤ pad P)
    (hs : AtStage hn P j rs (load f))
    (hz : ∀ i, rs.length ≤ i → load f i = Coordinates.encode (scalar 0))
    {t : Nat} (ht : t < coords P (k+1)) :
    Series.Signed (width P (k+1)) (digits P k j rs f t) := by
  let i : Fin (pad P) := ⟨t/(k+1),(Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr ht⟩
  let c : Fin (k+1) := ⟨t%(k+1), Nat.mod_lt t (Nat.succ_pos _)⟩
  have he : lane k i c = t := by
    unfold lane i c; simp only [Nat.mul_comm (t/(k+1)),Nat.div_add_mod]
  rw [← he]
  by_cases hi : i.val < rs.length
  · have hr := (coefficients hj hp hs).1
    have hc := code_eq hs (P := pad P) (Nat.le_max_left ..) hp hr hi c.isLt (words_exact f i c)
    rw [digits, coords, hc, ← encode_round P _ c]
    exact (valid_reference hs hi c).2
  · have hle := Nat.le_of_not_lt hi
    rw [empty_digits hj hp hs hle (hz _ hle)]
    exact SeriesDag.signed_zero _

#print axioms valid_reference
#print axioms digits_fit

end CCV.MixedTail
