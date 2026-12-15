import CCV.MixedDag.Defs
import CCV.SeriesDag.Depth

namespace CCV.MixedDag
open Sharing Series SeriesDag

/-- The signed dot product uses a double word and one guard bit per sum level. -/
theorem workWidth_dot_bound (n H : Nat) :
    2*workWidth n H + rounds n ≤ 8*(n+H+2)^2 := by
  have cap : 2^rounds n + 1 ≤ 2*(n+H+2) := by
    by_cases hz : n = 0
    · rw [hz, show 2^rounds 0 = 1 by decide]; omega
    · have := rounds_upper (Nat.pos_of_ne_zero hz); omega
  have prod := Nat.mul_le_mul_right (2*(n+H+2)) cap
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_mul_mul_comm, ← Nat.pow_two (n+H+2)] at prod
  have := rounds_le n
  rw [workWidth, show 2*H + 2*n + 4 = 2*(n+H+2) by omega]
  omega

theorem workWidth_bound (n H : Nat) : workWidth n H ≤ 4*(n+H+2)^2 := by
  have := workWidth_dot_bound n H
  omega

theorem workWidth_poly {n H : Nat → Nat} (hn : Poly n) (hh : Poly H) :
    Poly (fun i => workWidth (n i) (H i)) := by
  have hs := (hn.add hh).add (Poly.const 2)
  apply ((Poly.const 4).mul (hs.mul hs)).of_le
  intro i
  rw [← Nat.pow_two]
  exact workWidth_bound _ _

theorem passN_poly {W n : Nat → Nat} (hw : Poly W) (hn : Poly n) :
    Poly (fun i => passN (W i) (n i)) := by
  have ha := hw.adder (rounds_short hw)
  have hd := zdotN_poly hw hn
  have form := hn.mul (hn.mul ((hn.mul ha).add (hd.add ha)))
  have dbl := hn.mul (hn.mul (hd.add (hd.add (hw.resized.add ha))))
  have lin := (hw.add ((rounds_short hn).poly.mul dbl)).add (hn.mul hd)
  exact form.add lin

theorem solveN_poly {n H : Nat → Nat} (hn : Poly n) (hh : Poly H) :
    Poly (fun i => solveN (n i) (H i)) := by
  have hw := workWidth_poly hn hh
  exact hw.add ((rounds_short (hn.add (Poly.const 1))).poly.mul (passN_poly hw hn))

def depthConst : Nat := 1171

private theorem passD_cubic {W n R : Nat} (hr : 0 < R) (hn : rounds n ≤ R)
    (hd : dotH W n ≤ 5*R) : passD W n ≤ depthConst * R^3 := by
  have hw : rounds W ≤ 5*R := (rounds_spec _ _).mpr
    (Nat.le_trans (show W ≤ 2*W + rounds n by omega) ((rounds_spec _ _).mp hd))
  have dot := zdotD_quadratic (W := W) (n := n) (by omega) hd (by omega)
  rw [Nat.mul_pow, ← Nat.mul_assoc 15] at dot
  have hr2 : R ≤ R^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right R hr
  have hr3 : R^2 ≤ R^3 := Nat.pow_le_pow_right hr (by decide)
  have step : dblD W n ≤ 391*R^2 := by unfold dblD pushD addD; omega
  have dbl : doubleD W n (rounds n) ≤ 391*R^3 := by
    apply Nat.le_trans (Nat.mul_le_mul hn step)
    apply Nat.le_of_eq
    rw [Nat.mul_left_comm, show R^3 = R * R^2 from Nat.pow_succ']
  unfold passD formD linD addD depthConst
  omega

theorem solveD_log4 (n H : Nat) : solveD n H ≤ depthConst * rounds (n+H+2)^4 := by
  let R := rounds (n+H+2)
  have cov : n+H+2 ≤ 2^R := rounds_cover _
  have hr : 0 < R := by
    by_cases hz : R = 0
    · rw [hz, Nat.pow_zero] at cov
      omega
    · omega
  have hn : rounds n ≤ R := (rounds_spec _ _).mpr (by omega)
  have hp : rounds (n+1) ≤ R := (rounds_spec _ _).mpr (by omega)
  have hd : dotH (workWidth n H) n ≤ 5*R := by
    apply (rounds_spec _ _).mpr
    apply Nat.le_trans (workWidth_dot_bound n H)
    apply Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left cov 2))
    rw [show (8 : Nat) = 2^3 by decide, ← Nat.pow_mul, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_trans (Nat.mul_le_mul hp (passD_cubic hr hn hd))
  apply Nat.le_of_eq
  rw [Nat.mul_left_comm, show rounds (n+H+2)^4 = R * R^3 from Nat.pow_succ']

#print axioms workWidth_dot_bound
#print axioms workWidth_bound
#print axioms workWidth_poly
#print axioms solveN_poly
#print axioms solveD_log4

end CCV.MixedDag
