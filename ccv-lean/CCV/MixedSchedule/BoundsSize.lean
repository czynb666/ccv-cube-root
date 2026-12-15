import CCV.MixedSchedule.Base

namespace CCV.MixedSchedule.Bounds

open Replay (sizeBits)

variable {L c d x y P N : Nat}

/-- Leave room for the endpoint and the two spare values in `Replay.sizeBits`. -/
def Bound (L c d x : Nat) : Prop := x + 2 ≤ 2^c * (L+2)^d

theorem Bound.poly (h : Bound L c d x) : x + 2 ≤ (L+2)^(c+d) := by
  rw [Nat.pow_add]
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 2 ≤ L+2) _))

theorem Bound.fits (h : Bound L c d x) (hd : 0 < d) :
    x + 2 < 2^(c + d*sizeBits L) := by
  rw [Nat.pow_add, Nat.mul_comm d, Nat.pow_mul]
  exact Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_left (show L+2 < 2^sizeBits L from Nat.lt_log2_self) (by omega))
    (Nat.two_pow_pos _))

theorem Bound.log (h : Bound L c d x) (hd : 0 < d) :
    sizeBits x ≤ c + d*sizeBits L :=
  (Nat.log2_lt (by omega : x+2 ≠ 0)).mpr (h.fits hd)

theorem Bound.rounds_le (h : Bound L c d x) (hy : y ≤ x+2) :
    Series.rounds y ≤ c + d*sizeBits L := by
  rw [Series.rounds_spec, Nat.pow_add]
  exact Nat.le_trans hy (Nat.le_trans h
    (Nat.mul_le_mul_left _ (Replay.polynomial_fit _ _)))

theorem Bound.rounds (h : Bound L c d x) :
    Series.rounds (x+1) ≤ c + d*sizeBits L := h.rounds_le (Nat.le_succ _)

theorem Bound.mono (h : Bound L c d x) (hy : y ≤ x) : Bound L c d y :=
  Nat.le_trans (Nat.add_le_add_right hy 2) h

theorem Bound.mul {a b : Nat} (h : Bound L c d x) (g : Bound L a b y) :
    Bound L (c+a) (d+b) (x*y) := by
  unfold Bound
  rw [Nat.pow_add, Nat.pow_add, Nat.mul_mul_mul_comm]
  refine Nat.le_trans ?_ (Nat.mul_le_mul h g)
  rw [Nat.add_mul, Nat.mul_add]
  omega

theorem family {f : Nat → Nat} (h : ∀ t, Bound t c d (f t)) :
    Sharing.Poly f ∧ Sharing.Short (fun t => sizeBits (f t)) := by
  have hs : Sharing.Poly (fun t => f t + 2) := ⟨c+d, fun t => (h t).poly⟩
  exact ⟨hs.of_le (fun _ => Nat.le_add_right _ _), hs.bits⟩

/-- The exact cube test, including the tie at a perfect cube. -/
theorem stages_cube (P : Nat) :
    (stages P - 4096)^3 ≤ 4096^3 * P ∧ 4096^3 * P < (stages P)^3 := by
  obtain ⟨hu,hl⟩ := Capacity.blocks_spec P
  have e : stages P - 4096 = 4096 * (Capacity.blocks P - 1) := by
    rw [stages, Nat.mul_sub, Nat.mul_one]
  rw [e, stages, Nat.mul_pow, Nat.mul_pow]
  exact ⟨Nat.mul_le_mul_left _ hl, Nat.mul_lt_mul_of_pos_left hu (by decide)⟩

theorem stages_upper (P : Nat) : (stages P)^3 ≤ 8192^3 * (P+1) := by
  have hd : (Capacity.blocks P)^3 ≤ 2^3 * (P+1) := by
    by_cases h : Capacity.blocks P ≤ 1
    · have := Nat.pow_le_pow_left h 3
      omega
    · have he : Capacity.blocks P ≤ 2 * (Capacity.blocks P - 1) := by omega
      refine Nat.le_trans (Nat.pow_le_pow_left he 3) ?_
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.le.step (Capacity.blocks_spec P).2)
  rw [stages, Nat.mul_pow, show 8192 = 4096*2 from rfl, Nat.mul_pow 4096 2, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hd

theorem stages_le (P : Nat) : stages P ≤ 4096 * (P+1) := by
  apply Nat.mul_le_mul_left
  apply Capacity.blocks_le.mpr
  have h := Nat.pow_le_pow_right (Nat.succ_pos P) (by decide : 1 ≤ 3)
  rw [Nat.pow_one] at h
  exact h

theorem truncation (P N : Nat) :
    degree P N + 1 = 2^Series.rounds (bits P N) ∧
    bits P N ≤ degree P N + 1 ∧ degree P N + 1 < 2 * bits P N := by
  have e : degree P N + 1 = 2^Series.rounds (bits P N) :=
    Nat.sub_add_cancel (Nat.two_pow_pos _)
  rw [e]
  exact ⟨rfl, Series.rounds_cover _, Series.rounds_upper (by unfold bits; omega)⟩

/-- The denominator itself is not a polynomially bounded index. -/
theorem grid_length (P N : Nat) : Series.rounds (grid P N + 1) = bits P N + 1 := by
  apply Nat.le_antisymm
  · rw [Series.rounds_spec, grid, Nat.pow_succ]
    have := Nat.two_pow_pos (bits P N)
    omega
  · exact Nat.lt_of_not_ge (fun h => Nat.not_succ_le_self _
      ((Series.rounds_spec (grid P N + 1) (bits P N)).mp h))

theorem scale_length (N : Nat) {j : Nat} (hj : j ≤ stages P) :
    8^j ≤ 9^j ∧ 9^j < 2^(4*j+1) ∧ 4*j+1 ≤ width P N := by
  refine ⟨Nat.pow_le_pow_left (by decide) _, ?_, by unfold width bits; omega⟩
  have h := Nat.pow_le_pow_left (by decide : 9 ≤ 2^4) j
  rw [← Nat.pow_mul] at h
  exact Nat.lt_of_le_of_lt h (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

#print axioms Bound.poly
#print axioms Bound.log
#print axioms Bound.rounds
#print axioms family
#print axioms stages_cube
#print axioms stages_upper
#print axioms stages_le
#print axioms truncation
#print axioms grid_length
#print axioms scale_length

end CCV.MixedSchedule.Bounds
