import CCV.SeriesDag.Stages
import CCV.SeriesDag.Depth

namespace CCV.SeriesDag.Dynamic
open Sharing Series Mantissa

private theorem widen (m a z t r f e : Nat) :
    a+(z+(m*(m*t)+m*r))+(f+e) ≤ (m+1)*((a+(z+m*t))+((f+r)+e)) := by
  rw [Nat.succ_mul m]
  simp only [Nat.mul_add]
  omega

/-- Charge all m^2 quantizers, and both levels of mask selection, at every step. -/
theorem stepN_bound (m B j : Nat) :
    stepN m B j ≤ (m+1)*roundN m B (evalN B m + routeN B m) j :=
  widen m (m*alignN B j) (zeroN B) (thetaN (alignWidth B j) B) (routeN B m)
    (evalN B m) (advanceN m B j)

theorem iterateN_bound (m B j : Nat) :
    iterateN m B j ≤ (m+1)*bankN m B (evalN B m + routeN B m) j := by
  induction j with
  | zero => exact Nat.le_mul_of_pos_left (startN B) (Nat.succ_pos m)
  | succ j ih =>
    change iterateN m B j + stepN m B j ≤ (m+1)*(bankN m B (evalN B m + routeN B m) j +
      roundN m B (evalN B m + routeN B m) j)
    rw [Nat.mul_add]
    exact Nat.add_le_add ih (stepN_bound _ _ _)

theorem runN_poly {m h : Nat → Nat} (hm : Poly m) (hh : Poly h) :
    Poly (fun i => runN (m i) (h i)) := by
  have hb := bits_poly hm hh
  have hp := (hm.mul hb.selects).add (zsumN_poly hb hm)
  have hr := (hm.mul hp).add hp
  have hk := bankN_poly hm hb ((evalN_poly hb hm).add hr) hh
  apply (((hm.add (Poly.const 1)).mul hk).add (testN_poly hm hb hh)).of_le
  exact fun i => Nat.add_le_add_right (iterateN_bound (m i) (Defect.bits (m i) (h i)) (h i)) _

theorem routeD_bound (m h : Nat) :
    routeD (Defect.bits m h) m ≤ 6000 * logD m h ^ 2 := by
  let B := Defect.bits m h
  let L := 16*logD m h
  have hr : 0 < logD m h := Nat.succ_pos _
  have hl : 0 < L := Nat.mul_pos (by decide) hr
  have upper {u : Nat} (hu : u ≤ SeriesDag.span B m) : rounds u ≤ L :=
    (rounds_spec u _).mpr (Nat.le_trans hu ((rounds_spec _ _).mp (span_log m h)))
  have hb : rounds B ≤ L := upper (by unfold SeriesDag.span; omega)
  have hm : rounds m ≤ L := upper (by unfold SeriesDag.span; omega)
  have hs := zsumD_quadratic hl hb hm
  have hp : 0 < logD m h ^ 2 := Nat.pow_pos hr
  unfold L B at hs
  rw [Nat.mul_pow, ← Nat.mul_assoc 7] at hs
  unfold routeD pickD chooseD
  omega

theorem extraD_cubic (m h : Nat) :
    extraD m (Defect.bits m h) ≤ 606000 * logD m h ^ 3 := by
  have hr : 0 < logD m h := Nat.succ_pos _
  have h1 := Nat.le_trans (routeD_bound m h)
    (Nat.mul_le_mul_left 6000 (Nat.pow_le_pow_right hr (by decide : 2 ≤ 3)))
  have h2 := evalD_cubic m h
  unfold extraD
  omega

theorem runD_cubic (m h : Nat) :
    runD m h ≤ (h+1) * ((606000 + 1184*16^3) * logD m h ^ 3) := by
  apply Nat.le_trans (circuitD_cubic m h _)
  rw [Nat.mul_pow, ← Nat.mul_assoc 1184, Nat.add_mul 606000, Nat.mul_add (h+1)]
  exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_succ _) (extraD_cubic m h)) _

#print axioms runN_poly
#print axioms routeD_bound
#print axioms extraD_cubic
#print axioms runD_cubic

end CCV.SeriesDag.Dynamic
