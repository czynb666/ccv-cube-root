import CCV.Variance.Accumulation
import CCV.Variance.Scale
import CCV.Variance.Dyadic

namespace CCV.Variance

variable {H : Nat → Nat} {u v n M m : Nat}

private theorem le_of_power {x y : Nat} (d : Nat) (h : x^(d+1) ≤ y^(d+1)) : x ≤ y := by
  rcases Nat.le_total x y with le | le
  · exact le
  by_cases hx : x = 0
  · rw [hx]; exact Nat.zero_le _
  rw [Nat.pow_succ, Nat.pow_succ] at h
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le d)))
    (Nat.pow_pos (Nat.pos_of_ne_zero hx))

-- The cubic hypothesis and D ≤ 15360 M q give 900 n M² ≤ D² q.
private theorem base_coeff {D q : Nat} (hM : 0 < M)
    (bad : (240*M)^3*n ≤ D^3) (hi : D ≤ 15360*M*q) :
    16 * (2 * (27*n*M^2)) ≤ D^2*q := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 15360) hM)
  calc
    _ = (15360*16*2*27) * M^3*n := by rw [Nat.pow_succ M 2]; ac_rfl
    _ ≤ 240^3 * M^3 * n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    _ = (240*M)^3*n := by rw [Nat.mul_pow]
    _ ≤ D^3 := bad
    _ = D^2*D := Nat.pow_succ _ _
    _ ≤ D^2*(15360*M*q) := Nat.mul_le_mul_left _ hi
    _ = _ := by ac_rfl

theorem Run.start_mean (h : Run H u v) (hM : 0 < M) (hu : u ≤ 27*n*M^2)
    (bad : (240*M)^3*n ≤ H 1^3) (q : Nat) (hi : H 1 ≤ 15360*M*q) :
    4*H q ≤ H 1*q := by
  have hs := Nat.le_trans (h.sq_le q) (Nat.mul_le_mul_left 2 hu)
  apply le_of_power 1
  calc
    _ = 16 * (H q)^2 := Nat.mul_pow 4 (H q) 2
    _ ≤ 16 * (q * sq H q) := Nat.mul_le_mul_left _ (sq_bound h.history q)
    _ ≤ 16 * (q * (2 * (27*n*M^2))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)
    _ = q * (16 * (2 * (27*n*M^2))) := by ac_rfl
    _ ≤ q * (H 1^2*q) := Nat.mul_le_mul_left q (base_coeff hM bad hi)
    _ = (H 1*q)^2 := by rw [Nat.mul_pow, Nat.pow_two q]; ac_rfl

theorem Run.half_gap (h : Run H u v) (hn : 0 < n) (hM : 0 < M) (hv : v ≤ 432*n*M^4)
    (bad : (240*M)^3*n ≤ H 1^3) (s j : Nat) (hs : 0 < s)
    (lo : 7680*M*(2*s*2^j) ≤ H 1) (hi : H 1 ≤ 15360*M*(2*s*2^j)) :
    14*10^j*(2*H s - H (2*s)) ≤ 9^j*H 1*(2*s) := by
  apply scale_bound hM hn (by omega : 2 ≤ 2*s) lo hi bad
  have bound := h.variance_le (24*M*8^j) (5^j) (2*s)
  exact Nat.le_trans (Nat.mul_le_mul_right _ (half_le_variance h.history s))
    (Nat.le_trans bound (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hv)) _))

/-- A finite sequence of local updates suffices; no endpoint energy estimate is assumed. -/
theorem Run.cube_lt (h : Run H u v) (hn : 0 < n) (hM : 0 < M)
    (hu : u ≤ 27*n*M^2) (hv : v ≤ 432*n*M^4) : H 1 ^ 3 < (240*M)^3*n := by
  apply Nat.lt_of_not_ge
  intro bad
  have hd : 0 < H 1 := by
    apply Nat.pos_of_ne_zero
    intro e
    have pos : 0 < (240*M)^3*n := Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (by decide) hM)) hn
    rw [e] at bad
    exact Nat.not_le_of_gt pos bad
  exact dyadic_false hM hd rfl (fun q _ => h.start_mean hM hu bad q) (h.half_gap hn hM hv bad)

theorem Run.zero_first (h : Run H u v) (hu : u = 0) : H 1 = 0 := by
  have hs := Nat.le_trans (sq_bound h.history 1) (Nat.mul_le_mul_left 1 (h.sq_le 1))
  rw [hu] at hs
  exact Nat.eq_zero_of_le_zero (le_of_power 1 (y := 0) hs)

theorem Run.cube_le (h : Run H u v) (hM : 0 < M)
    (hu : u ≤ 27*n*M^2) (hv : v ≤ 432*n*M^4) : H 1 ^ 3 ≤ (240*M)^3*n := by
  cases n with
  | zero =>
    have hz : u = 0 := by simpa using hu
    simp [h.zero_first hz]
  | succ n => exact Nat.le_of_lt (h.cube_lt (Nat.succ_pos n) hM hu hv)

/-- Includes n = 0 and M = 0, where the linear budget alone forces a zero peak. -/
theorem Run.cube_bound (h : Run H u v) (hu : u ≤ 27*n*M^2) (hv : v ≤ 432*n*M^4) :
    H 1 ^ 3 ≤ (240*M)^3*n := by
  cases M with
  | zero =>
    have hz : u = 0 := by simpa using hu
    simp [h.zero_first hz]
  | succ M => exact h.cube_le (Nat.succ_pos M) hu hv

theorem Run.height_le (h : Run H u v) (hnm : n ≤ m^3)
    (hu : u ≤ 27*n*M^2) (hv : v ≤ 432*n*M^4) : H 1 ≤ 240*M*m := by
  apply le_of_power 2
  rw [Nat.mul_pow (240*M)]
  exact Nat.le_trans (h.cube_bound hu hv) (Nat.mul_le_mul_left _ hnm)

#print axioms Run.start_mean
#print axioms Run.half_gap
#print axioms Run.cube_lt
#print axioms Run.cube_le
#print axioms Run.cube_bound
#print axioms Run.height_le

end CCV.Variance
