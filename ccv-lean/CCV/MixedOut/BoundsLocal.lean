import CCV.MixedOut.Base

namespace CCV.MixedOut

open MixedSchedule Sharing
open Series (rounds rounds_cover rounds_spec)
open MixedSchedule.Readout (work height)

variable {P n k x : Nat}

theorem totalN_zero (n : Nat) : totalN 0 n = 0 := by
  simp only [totalN, Route.total, Nat.mul_zero, Nat.zero_mul, Nat.zero_add]

theorem totalD_zero (n : Nat) : totalD 0 n = 0 := rfl

private theorem work_le (P n : Nat) (hk : k ≤ 8) : work P n k ≤ 2^height P n := by
  have hw : work P n k ≤ work P n 8 :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk)
  exact Nat.le_trans hw (Nat.le_trans (Nat.le_add_right _ n) (rounds_cover _))

private theorem rounds_le_height (P n : Nat) : rounds n ≤ height P n :=
  (rounds_spec ..).mpr (Nat.le_trans (Nat.le_add_left _ (work P n 8)) (rounds_cover _))

private theorem slots_le {r H : Nat} (hr : r ≤ H) (c : Nat) :
    slots (2*r+c) ≤ 2^(c+1) * (2^H)^2 := by
  rw [slots, ← Nat.pow_mul, ← Nat.pow_add]
  exact Nat.le_trans (Nat.sub_le ..) (Nat.pow_le_pow_right (by decide) (by omega))

private theorem patch_word_le {H z : Nat} (hz : z ≤ 2^H) (c : Nat) :
    z * slots (2*H+c) ≤ 2^(c+1) * (2^H)^3 := by
  refine Nat.le_trans (Nat.mul_le_mul hz (slots_le (Nat.le_refl H) c)) (Nat.le_of_eq ?_)
  rw [Nat.mul_left_comm, show (2^H)^3 = 2^H * (2^H)^2 from Nat.pow_succ']

private theorem tree_le {H t z : Nat} (ht : t ≤ H) (hz : z ≤ 2^H) :
    sumTreeN H t z ≤ 1 + 32 * (2^H)^4 := by
  unfold sumTreeN wordTreeN addN
  apply Nat.add_le_add_left
  have h : 2^t - 1 ≤ 2^H := Nat.le_trans (Nat.sub_le ..) (Nat.pow_le_pow_right (by decide) ht)
  refine Nat.le_trans (Nat.mul_le_mul h (patch_word_le hz 4)) (Nat.le_of_eq ?_)
  change 2^H * (32 * (2^H)^3) = _
  rw [Nat.mul_left_comm, show (2^H)^4 = 2^H * (2^H)^3 from Nat.pow_succ']

/-- A patch pays for one carry computation. Summation and multiplication
    use at most `2^height` such word additions, not a patch of the whole tree. -/
theorem stepN_le (P n : Nat) (hk : k < 8) : stepN P n k ≤ 512 * (2^height P n)^4 := by
  let H := height P n
  let w := work P n k
  let u := work P n (k+1)
  let q := 2^H
  have hq : 0 < q := Nat.two_pow_pos _
  have hu : u ≤ q := work_le P n hk
  have hd : 2*w ≤ q := by
    have e : u = 2*w := by
      unfold u w work
      rw [Nat.pow_succ, Nat.mul_comm (2^k), Nat.mul_assoc]
    exact e ▸ hu
  have hr : rounds n ≤ w := Nat.le_trans (by omega : rounds n ≤ width P n + rounds n + 5)
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k))
  have ha : addN H u ≤ 32*q^3 := patch_word_le hu 4
  have hs : subN H u ≤ 64*q^3 := patch_word_le hu 5
  have hp : 2*w * shiftedPartialN (2*w) ≤ 2*q^2 := by
    have h : shiftedPartialN (2*w) ≤ 2*q := by unfold shiftedPartialN; omega
    refine Nat.le_trans (Nat.mul_le_mul hd h) (Nat.le_of_eq ?_)
    rw [Nat.mul_left_comm, Nat.pow_two]
  have hm : sumTreeN H H (2*w) ≤ 1+32*q^4 := tree_le (Nat.le_refl H) hd
  have ht : sumWideN H (rounds n) w ≤ 1+32*q^4 :=
    tree_le (rounds_le_height P n) (by change w + rounds n ≤ q; omega)
  have := Nat.pow_le_pow_right hq (by decide : 2 ≤ 4)
  have := Nat.pow_le_pow_right hq (by decide : 3 ≤ 4)
  have : 0 < q^4 := Nat.pow_pos hq
  change addN H u + subN H u + (2*w * shiftedPartialN (2*w) + sumTreeN H H (2*w)) +
    sumWideN H (rounds n) w ≤ 512*q^4
  omega

theorem wordN_le (P : Nat) (hx : n+3 ≤ x) (hk : k ≤ 8) :
    wordN P n k ≤ x^k * (512 * (2^height P n)^4) := by
  have hx' : 0 < x := by omega
  induction k with
  | zero =>
    rw [wordN, Nat.pow_zero, Nat.one_mul]
    have h := Nat.pow_le_pow_right (Nat.two_pow_pos (height P n)) (by decide : 1 ≤ 4)
    rw [Nat.pow_one] at h
    exact Nat.le_trans (work_le P n (Nat.zero_le _)) (by omega)
  | succ k ih =>
    have hs := Nat.le_trans (stepN_le P n hk) (Nat.le_mul_of_pos_left _ (Nat.pow_pos (n := k) hx'))
    rw [wordN, show x^(k+1) = x*x^k from Nat.pow_succ', Nat.mul_assoc x]
    refine Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (ih (by omega))) hs) ?_
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hx

/-- Charge the seven levels and one factor for all ports to the number
    of record fields. The fourth power is the local arithmetic cost. -/
theorem totalN_scale (P n : Nat) :
    totalN P n ≤ 2^13 * (((n+5)*P)^8 * (2^height P n)^4) := by
  by_cases hp : P = 0
  · rw [hp, totalN_zero]; exact Nat.zero_le _
  let x := (n+5)*P
  let q := 2^height P n
  let a := x^7 * (512*q^4)
  have hn : n+5 ≤ x := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hp)
  have hP : P ≤ x := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hx : 0 < x := by omega
  have hq : 0 < q := Nat.two_pow_pos _
  have hs : 512*q^2 ≤ a := Nat.le_trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq (by decide : 2 ≤ 4)))
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos hx))
  have hrow : slots (rowH n) ≤ a := Nat.le_trans (slots_le (rounds_le_height P n) 8) hs
  have hc : cmpN P n ≤ 3*a := by
    have hw : wordN P n 7 ≤ a := wordN_le P (by omega) (by decide)
    have hl : sleN (height P n) (work P n 7) ≤ 64*q^2 := slots_le (Nat.le_refl _) 5
    unfold cmpN
    omega
  have he : checksN P n + rowN n ≤ (7*n+14)*a := by
    have hm := Nat.mul_le_mul_left n hc
    rw [Nat.mul_left_comm n 3] at hm
    have ht := Nat.mul_le_mul_left (n+7) hrow
    rw [Nat.add_mul n 7 a] at ht
    have : 0 < q^2 := Nat.pow_pos hq
    rw [checksN, rowN, show slots 1 = 3 from rfl, Nat.add_mul (7*n), Nat.mul_assoc 7]
    omega
  have hr : width P n * (8*(17*P+1)) ≤ a := by
    have hw : width P n ≤ q^4 := by
      have hu : work P n 0 ≤ q := work_le P n (Nat.zero_le _)
      rw [work, Nat.pow_zero, Nat.one_mul] at hu
      have h := Nat.pow_le_pow_right hq (by decide : 1 ≤ 4)
      rw [Nat.pow_one] at h
      omega
    have hx7 := Nat.pow_le_pow_right hx (by decide : 1 ≤ 7)
    rw [Nat.pow_one] at hx7
    have hp' : 8*(17*P+1) ≤ 512*x^7 := by omega
    refine Nat.le_trans (Nat.mul_le_mul hw hp') (Nat.le_of_eq ?_)
    unfold a
    ac_rfl
  have hall : n * (width P n * (8*(17*P+1))) + (checksN P n + rowN n) ≤ 8*(n+5)*a := by
    refine Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left n hr) he) ?_
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold totalN
  refine Nat.le_trans (Nat.add_le_add (Route.cost_bound P n) (Nat.le_refl _)) ?_
  rw [← Nat.mul_add]
  refine Nat.le_trans (Nat.mul_le_mul_left _ hall) (Nat.le_of_eq ?_)
  change 2*P * (8*(n+5)*(x^7 * (512*q^4))) = (2*8*512)*(x^8 * q^4)
  rw [Nat.pow_succ x 7]
  unfold x
  ac_rfl

#print axioms totalN_zero
#print axioms totalD_zero
#print axioms stepN_le
#print axioms wordN_le
#print axioms totalN_scale

end CCV.MixedOut
