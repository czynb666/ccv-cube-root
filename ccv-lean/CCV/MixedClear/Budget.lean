import CCV.MixedClear.Base
import CCV.MixedDag.Allocation

namespace CCV.MixedClear
open Sharing Series MixedBridge

variable {n b : Nat}

/-- The same logarithm covers a double word, all factors in a lane,
    and the argument of the integer solver's depth bound. -/
def levels (n b : Nat) := rounds (2*width n b)

theorem width_ge (n b : Nat) : 2*n+2 ≤ width n b := by
  have h := Nat.le_mul_of_pos_left (slope n (coefBits n b)) (show 0 < 2*n+1 by omega)
  unfold width bits MixedBridge.budget
  unfold slope at *
  omega

theorem width_bound (n b : Nat) : 2*width n b ≤ 32*(n+b+2)^6 := by
  let x := n+b+2
  have hx : 0 < x := Nat.succ_pos _
  have hn : n+1 ≤ x := by unfold x; omega
  have h1 : b+b*n ≤ x^2 := by
    rw [Nat.add_comm, ← Nat.mul_succ, Nat.pow_two]
    exact Nat.mul_le_mul (by unfold x; omega) hn
  have h2 : b+(b+b*n)*n ≤ x^3 := by
    have a := Nat.mul_le_mul h1 hn
    rw [Nat.mul_succ, show x^2*x = x^3 from (Nat.pow_succ x 2).symm] at a
    omega
  have hd : denBits n b ≤ x^4 := by
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul h2 (by omega)
  have h3 := Nat.mul_le_mul hd (show 2*n+1+1 ≤ 2*x by omega)
  rw [Nat.mul_succ (denBits n b), Nat.mul_left_comm _ 2,
    show x^4*x = x^5 from (Nat.pow_succ x 4).symm] at h3
  have hx5 : x ≤ x^5 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hx (by decide : 1 ≤ 5)
  have hs : slope n (coefBits n b) ≤ 4*x^5 := by
    unfold slope coefBits
    unfold x at *
    omega
  have hb := Nat.mul_le_mul (show 2*n+1 ≤ 2*x by omega) hs
  rw [Nat.mul_mul_mul_comm, show x*x^5 = x^6 from Eq.symm Nat.pow_succ'] at hb
  have : 0 < x^6 := Nat.pow_pos hx
  change 2*((2*n+1)*slope n (coefBits n b)+2) ≤ 32*x^6
  omega

theorem levels_pos (n b : Nat) : 0 < levels n b := by
  have cov : 2*width n b ≤ 2^levels n b := rounds_cover _
  have := width_ge n b
  by_cases h : levels n b = 0
  · rw [h, Nat.pow_zero] at cov
    omega
  · omega

theorem levels_log (n b : Nat) : levels n b ≤ 11 * rounds (n+b+2) := by
  have cov := rounds_cover (n+b+2)
  have hp : 0 < rounds (n+b+2) := by
    by_cases h : rounds (n+b+2) = 0
    · rw [h, Nat.pow_zero] at cov
      omega
    · omega
  apply (rounds_spec _ _).mpr
  apply Nat.le_trans (width_bound n b)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cov 6))
  rw [show (32 : Nat) = 2^5 by decide, ← Nat.pow_mul, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem levels_cover {k : Nat} (h : k ≤ 2*width n b) : rounds k ≤ levels n b :=
  (rounds_spec _ _).mpr (Nat.le_trans h (rounds_cover _))

theorem divideD_bound (n b : Nat) : divideD (width n b) ≤ 576 * levels n b ^ 3 := by
  have h := width_ge n b
  have cov : 2*width n b ≤ 2^levels n b := rounds_cover _
  have hh : Words.Bits.rounds (width n b) ≤ levels n b :=
    (Nat.log2_lt (by omega : width n b ≠ 0)).mpr (by omega)
  exact Nat.le_trans (divideD_cubic _) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _))

theorem timesD_bound (n b : Nat) : timesD (levels n b) ≤ 8 * levels n b ^ 2 := by
  have hp := levels_pos n b
  have h := Nat.le_mul_of_pos_right (levels n b) hp
  unfold timesD mulWordD shiftedPartialD sumTreeD addD
  rw [Nat.pow_two, Nat.mul_add, Nat.mul_left_comm _ 2]
  omega

theorem prodD_bound {t : Nat} (h : t ≤ levels n b) :
    prodD (width n b) t ≤ 8 * levels n b ^ 3 := by
  apply Nat.le_trans (Nat.mul_le_mul h (timesD_bound n b))
  apply Nat.le_of_eq
  rw [Nat.mul_left_comm, show levels n b ^ 3 = levels n b * levels n b ^ 2 from Nat.pow_succ']

theorem solveD_bound (n b : Nat) :
    MixedDag.solveD n (bits n b) ≤ MixedDag.depthConst * levels n b ^ 4 := by
  have hw := width_ge n b
  have h : n+bits n b+2 ≤ 2*width n b := by unfold width at *; omega
  exact Nat.le_trans (MixedDag.solveD_log4 _ _)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (levels_cover h) _))

variable {p q W t : Nat → Nat}

theorem width_poly (hp : Poly p) (hq : Poly q) : Poly (fun i => width (p i) (q i)) :=
  (bits_poly hp hq).add (Poly.const 2)

theorem prodN_poly (hw : Poly W) (ht : Short t) : Poly (fun i => prodN (W i) (t i)) :=
  hw.products (SeriesDag.rounds_short hw.twice) (SeriesDag.rounds_short hw.twice) ht

theorem signedN_poly (hw : Poly W) : Poly (fun i => sMulWordN (rounds (2*W i)) (W i)) :=
  let hh := SeriesDag.rounds_short hw.twice
  (hw.twice.mul ((Poly.const 1).add hw.twice)).add (hw.twice.sum hh hh)

#print axioms width_bound
#print axioms levels_log
#print axioms divideD_bound
#print axioms prodD_bound
#print axioms solveD_bound

end CCV.MixedClear
