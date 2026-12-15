import CCV.Prefix.Basic

namespace CCV.Prefix

private theorem psum_le_of_step (f v : Nat → Nat)
    (step : ∀ i, 1 ≤ i → f i + v (i + 1) ≤ v i) (n : Nat) :
    psum f n ≤ v 1 := by
  suffices psum f n + v (n + 1) ≤ v 1 from Nat.le_trans (Nat.le_add_right _ _) this
  induction n with
  | zero => exact Nat.le_of_eq (Nat.zero_add (v 1))
  | succ n ih =>
    rw [psum, Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left (step (n + 1) (Nat.succ_pos n)) _) ih

private theorem window_energy_succ {z h : Nat → Nat} {c lo hi : Nat}
    (dec : ∀ i, 1 ≤ i → z (i + 1) ≤ z i)
    (win : ∀ i, 1 ≤ i → 0 < h i → h i ≤ c ∧ z i ≤ hi ∧ lo ≤ z (i + 1))
    (q n : Nat) :
    psum (fun i => h i * (z i - z (i + 1)) ^ (q + 1)) n ≤ c * (hi - lo) ^ (q + 1) := by
  let w := hi - lo
  let u (i : Nat) := min (z i - lo) w
  let K := c * w ^ q
  -- On a charged rank the clipped height drops by the full gap.
  calc
    _ ≤ K * u 1 := by
      refine psum_le_of_step _ (fun i => K * u i) ?_ n
      intro i hi₁
      have hz := dec i hi₁
      by_cases hh : 0 < h i
      · obtain ⟨hc, hup, hlow⟩ := win i hi₁ hh
        have hg : z i - z (i + 1) ≤ w :=
          Nat.le_trans (Nat.sub_le_sub_left hlow _) (Nat.sub_le_sub_right hup lo)
        have drop : z i - z (i + 1) + u (i + 1) = u i := by
          unfold u
          rw [Nat.min_eq_left (Nat.sub_le_sub_right (Nat.le_trans hz hup) lo),
            Nat.min_eq_left (Nat.sub_le_sub_right hup lo), ← Nat.add_sub_assoc hlow,
            Nat.sub_add_cancel hz]
        rw [Nat.pow_succ, ← Nat.mul_assoc]
        have hK : h i * (z i - z (i + 1)) ^ q ≤ K :=
          Nat.mul_le_mul hc (Nat.pow_le_pow_left hg q)
        exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hK) _)
          (Nat.le_of_eq (by rw [← Nat.mul_add, drop]))
      · rw [Nat.eq_zero_of_le_zero (Nat.le_of_not_gt hh), Nat.zero_mul, Nat.zero_add]
        exact Nat.mul_le_mul_left K (Nat.le_min.mpr
          ⟨Nat.le_trans (Nat.min_le_left _ _) (Nat.sub_le_sub_right hz lo), Nat.min_le_right _ _⟩)
    _ ≤ K * w := Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
    _ = c * (hi - lo) ^ (q + 1) := by rw [Nat.pow_succ, ← Nat.mul_assoc]

/-- Weighted linear and cubic gaps supported in a common rank window. -/
theorem window_energy {z h : Nat → Nat} {c lo hi : Nat}
    (dec : ∀ i, 1 ≤ i → z (i + 1) ≤ z i)
    (win : ∀ i, 1 ≤ i → 0 < h i → h i ≤ c ∧ z i ≤ hi ∧ lo ≤ z (i + 1))
    (n : Nat) :
    psum (fun i => h i * (z i - z (i + 1)) ^ 1) n ≤ c * (hi - lo) ^ 1 ∧
    psum (fun i => h i * (z i - z (i + 1)) ^ 3) n ≤ c * (hi - lo) ^ 3 :=
  ⟨window_energy_succ dec win 0 n, window_energy_succ dec win 2 n⟩

#print axioms window_energy

end CCV.Prefix
