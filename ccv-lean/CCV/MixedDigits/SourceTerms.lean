import CCV.MixedDigits.Base
import CCV.MixedCoefficients.PortSource
import CCV.Sharing.TreeCheck

namespace CCV.MixedDigits
open MixedCoefficients MixedStatic Sharing
open Lift.Mixed (Source)

variable {k j L : Nat}

/-- The scalar coordinate is the only live one, including on padded rows. -/
def srcTerm {k : Nat} (o : Source) (t c : Nat) : Term (k+1) :=
  if c = 0 then
    match o with
    | .high => if t = 0 then .scale else .zero
    | .low => .mul (.inv .scale) (if (t+1) % 2 = 0 then .one else .neg .one)
  else .zero

theorem srcTerm_eval (o : Source) (j w t i c : Nat) :
    (srcTerm (k := k) o t c).eval j = (staticRow (k := k) j w t i c (some (.src o))).u := by
  cases c with
  | zero =>
    cases o <;> simp only [srcTerm, ite_true, staticRow, stripInv, row, mcoord, mscalar,
      high, low, fsign] <;> split <;> rfl
  | succ c => cases o <;> simp [srcTerm, staticRow, stripInv, row, mcoord, mscalar, Term.eval]

theorem scale_num_pos (j : Nat) : 0 < (fscale j).num :=
  Int.ofNat_lt.mpr (Nat.pow_pos (by decide : 0 < 9))

theorem srcTerm_valid (o : Source) (j t c : Nat) :
    Term.Valid j 4 (srcTerm (k := k) o t c) := by
  unfold srcTerm
  split
  · cases o with
    | high =>
      change Term.Valid j 4 (if t = 0 then Term.scale else Term.zero : Term (k+1))
      split <;> constructor
    | low =>
      refine .mul (.inv .scale (scale_num_pos j)) ?_
      split
      · exact .one
      · exact .neg .one
  · exact .zero

theorem scaleHeight_le (hw : 2*(4*j+1)+1 ≤ 2^L) : Words.scaleHeight j ≤ L :=
  (Nat.log2_lt (by omega : 2*(4*j+1) ≠ 0)).mpr hw

/-- A join is one partial-product layer and an entire tree of carry adders. -/
theorem scalePowerD_bound (hl : 0 < L) (hw : 2*(4*j+1)+1 ≤ 2^L) :
    scalePowerD j ≤ 8*L^3 := by
  have hh := scaleHeight_le hw
  have ha : addD (Words.scaleHeight j) ≤ 7*L := by unfold addD; omega
  have hs : sumTreeD (Words.scaleHeight j) (Words.scaleHeight j) ≤ 7*L^2 := by
    rw [Nat.pow_two]
    exact Nat.le_trans (Nat.mul_le_mul hh ha) (Nat.le_of_eq (Nat.mul_left_comm L 7 L))
  have hm : mulWordD (Words.scaleHeight j) (Words.scaleHeight j) ≤ 8*L^2 := by
    have : 0 < L^2 := Nat.pow_pos hl
    unfold mulWordD shiftedPartialD
    omega
  apply Nat.le_trans (Nat.mul_le_mul hh hm)
  rw [Nat.mul_left_comm, show L^3 = L * L^2 from Nat.pow_succ']
  exact Nat.le_refl _

/-- Charge both product trees and both low-word copies in `Ports.scaleB`. -/
theorem scaleD_bound (hl : 0 < L) (hw : 2*(4*j+1)+1 ≤ 2^L) :
    Ports.scaleD j ≤ 18*L^3 := by
  have := scalePowerD_bound hl hw
  have : 0 < L^3 := Nat.pow_pos hl
  unfold Ports.scaleD Ports.powerD lowD
  omega

theorem scalePower_charged (c : Bool) (hl : 0 < L) (hw : 2*(4*j+1)+1 ≤ 2^L) :
    TreeResult 0 (scalePowerB j c) (scalePowerN j) [] (4*j+1) (8*L^3) ((8+c.toNat)^j) := by
  have h := scalePowerB_correct j c
  exact ⟨h.size, h.safe, h.value, fun i hi => ⟨(h.bits i hi).1,
    Nat.le_trans (h.bits i hi).2 (scalePowerD_bound hl hw)⟩⟩

end CCV.MixedDigits
