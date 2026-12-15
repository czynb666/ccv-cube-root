import CCV.MixedTail.Defs
import CCV.MixedClear.Budget

namespace CCV.MixedTail
open Sharing MixedClear SeriesDag
open Series (rounds rounds_cover rounds_spec rounds_le)

variable {m L b p w : Nat → Nat}

theorem temp_poly (hm : Poly m) (hL : Poly L) (hb : Poly b) (hp : Poly p) (hw : Poly w) :
    Poly (fun i => temp (m i) (L i) (b i) (p i) (w i)) := by
  have hn := hL.mul hm
  have hu := MixedClear.width_poly hn hb
  have hs := (hp.add ((Poly.const 3).mul hL)).add (hu.mul hn.twice)
  exact (((hs.add hw).add hu).add hL).add (Poly.const 2)

theorem advanceN_poly (hm : Poly m) (hL : Poly L) (hb : Poly b) (hp : Poly p) (hw : Poly w) :
    Poly (fun i => advanceN (m i) (L i) (b i) (p i) (w i)) := by
  have ht := temp_poly hm hL hb hp hw
  have hk := hL.add (Poly.const 1)
  have hs := (prodN_poly ht (rounds_short (hL.mul hm).twice)).add ht.resized
  have hc := (hk.mul hs).add ((zdotN_poly ht hk).add ht.gridCost)
  exact hs.add (ht.resized.add (hm.mul hc))

/-- The doubled dot product with its guard bits and the signed grid output
    both fit below four temporary words. -/
private theorem span_bound (m L b p w : Nat) :
    4*temp m L b p w ≤ 256*(m+L+b+p+w+2)^14 := by
  let x := m+L+b+p+w+2
  have hx : 0 < x := Nat.succ_pos _
  have hn : L*m+b+2 ≤ x^2 := by
    have h := Nat.mul_le_mul (show L+1 ≤ x by unfold x; omega) (show m+b+2 ≤ x by unfold x; omega)
    rw [Nat.succ_mul, ← Nat.pow_two] at h
    have := Nat.mul_le_mul_left L (show m ≤ m+b+2 by omega)
    omega
  have hu : 2*width (L*m) b ≤ 32*x^12 := by
    apply Nat.le_trans (width_bound _ _)
    rw [show x^12 = (x^2)^6 from Nat.pow_mul x 2 6]
    exact Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hn 6)
  have hs : width (L*m) b * (2*(L*m)) ≤ 32*x^14 := by
    rw [Nat.mul_left_comm, ← Nat.mul_assoc, show x^14 = x^12*x^2 from Nat.pow_add x 12 2,
      ← Nat.mul_assoc 32]
    exact Nat.mul_le_mul hu (by omega)
  have hx12 : x^12 ≤ x^14 := Nat.pow_le_pow_right hx (by decide)
  have hx14 : x ≤ x^14 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hx (by decide : 1 ≤ 14)
  unfold temp scaleBits
  unfold x at *
  omega

private theorem product_cubic {W t R : Nat} (hr : 0 < R) (hw : rounds (2*W) ≤ R) (ht : t ≤ R) :
    prodD W t ≤ 8*R^3 := by
  have hm : timesD (rounds (2*W)) ≤ 8*R^2 := by
    change 1 + zsumD (2*W) (2*W) ≤ _
    have := zsumD_quadratic hr hw hw
    have : 0 < R^2 := Nat.pow_pos hr
    omega
  apply Nat.le_trans (Nat.mul_le_mul ht hm)
  apply Nat.le_of_eq
  rw [Nat.mul_left_comm, show R^3 = R * R^2 from Nat.pow_succ']

private theorem advance_cubic (m L b p w R : Nat) (hr : 0 < R)
    (hc : 4*temp m L b p w ≤ 2^R) : advanceD m L b p w ≤ 654*R^3 := by
  let W := temp m L b p w
  have hW : 2*(L*m) ≤ W ∧ L+2 ≤ W := by
    have := width_ge (L*m) b
    unfold W temp
    omega
  have small {k : Nat} (hk : k ≤ 4*W) : rounds k ≤ R :=
    (rounds_spec _ _).mpr (Nat.le_trans hk hc)
  have hs := product_cubic (W := W) (t := rounds (2*(L*m))) hr (small (by omega)) (small (by omega))
  have hd : dotH W (L+1) ≤ R := small (by have := rounds_le (L+1); omega)
  have hdot := zdotD_quadratic hr hd (small (by omega))
  have hg : Words.Bits.rounds (2*W+1) ≤ R :=
    (Nat.log2_lt (by omega : 2*W+1 ≠ 0)).mpr (Nat.lt_of_lt_of_le (by omega : 2*W+1 < 4*W) hc)
  have hgrid := Nat.le_trans (gridTwosD_cubic W) (Nat.mul_le_mul_left 620 (Nat.pow_le_pow_left hg 3))
  have h2 : R^2 ≤ R^3 := Nat.pow_le_pow_right hr (by decide)
  have h3 : 0 < R^3 := Nat.pow_pos hr
  simp only [advanceD, cellD, scaleD, unitD, pushD]
  unfold W at hs hdot hgrid
  omega

def depthConst : Nat := 654 * 22^3

theorem advanceD_log3 (m L b p w : Nat) :
    advanceD m L b p w ≤ depthConst * rounds (m+L+b+p+w+2)^3 := by
  let r := rounds (m+L+b+p+w+2)
  have hc : m+L+b+p+w+2 ≤ 2^r := rounds_cover _
  have hr : 0 < r := by
    by_cases h : r = 0
    · rw [h, Nat.pow_zero] at hc
      omega
    · omega
  have hW : 4*temp m L b p w ≤ 2^(22*r) := by
    apply Nat.le_trans (span_bound m L b p w)
    apply Nat.le_trans (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left hc 14))
    rw [show (256 : Nat) = 2^8 by decide, ← Nat.pow_mul, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [depthConst, Nat.mul_assoc, ← Nat.mul_pow]
  exact advance_cubic m L b p w (22*r) (by omega) hW

#print axioms temp_poly
#print axioms advanceN_poly
#print axioms advanceD_log3

end CCV.MixedTail
