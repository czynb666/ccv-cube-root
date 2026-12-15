import CCV.Words.Carry
import CCV.Words.Wiring

namespace CCV.Words.Bits

open Wire
variable {H t W k j d : Nat} {y : Word}

/-- Bit-length thresholds are computed from the input, not supplied by the generator. -/
def threshold (H t W : Nat) (y : Word) (j : Nat) : Expr :=
  if j < W then ule H t (unitAt j) y else .lit false

def active (H t W : Nat) (y : Word) (j : Nat) : Expr :=
  .and (threshold H t W y j) (.not (threshold H t W y (j+1)))

def divisor (H t W : Nat) (y : Word) (j : Nat) : Word :=
  choose (active H t W y j) y (unitAt j)

theorem eval_threshold (ρ : Nat → Bool) (ht : t ≤ 2^H) (hw : W ≤ t)
    (hy : val ρ t y < 2^W) (j : Nat) :
    (threshold H t W y j).eval ρ = decide (2^j ≤ val ρ t y) := by
  unfold threshold
  split
  next hj => rw [eval_ule ρ ht, unit_val, ite_eq_left (Nat.lt_of_lt_of_le hj hw)]
  next hj =>
    have h : val ρ t y < 2^j := Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Expr.eval, Nat.not_le.mpr h]

theorem eval_active (ρ : Nat → Bool) (ht : t ≤ 2^H) (hw : W ≤ t)
    (hy : val ρ t y < 2^W) (j : Nat) :
    (active H t W y j).eval ρ = true ↔ 2^j ≤ val ρ t y ∧ val ρ t y < 2^(j+1) := by
  simp [active, Expr.eval, eval_threshold ρ ht hw hy]

theorem divisor_valid (ρ : Nat → Bool) (ht : t ≤ 2^H) (hw : W ≤ t)
    (hy : val ρ t y < 2^W) (hj : j < W) :
    2^j ≤ val ρ t (divisor H t W y j) ∧ val ρ t (divisor H t W y j) < 2^(j+1) := by
  rw [divisor, choose_val]
  split
  next h => exact (eval_active ρ ht hw hy j).mp h
  next =>
    rw [unit_val, ite_eq_left (Nat.lt_of_lt_of_le hj hw)]
    exact ⟨Nat.le_refl _, Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)⟩

/-- A `2^k`-leaf parallel selection can implement any family indexed by the leading bit. -/
theorem leading_val (ρ : Nat → Bool) (ht : t ≤ 2^H) (hw : W ≤ t) (hk : W ≤ 2^k)
    (hy : val ρ t y < 2^W) (hp : 0 < val ρ t y) (f : Nat → Word) :
    ∃ j, j < W ∧ 2^j ≤ val ρ t y ∧ val ρ t y < 2^(j+1) ∧
      val ρ t (divisor H t W y j) = val ρ t y ∧
      val ρ t (pick (threshold H t W y) f k 0) = val ρ t (f j) := by
  have hl : (threshold H t W y 0).eval ρ = true := by
    rw [eval_threshold ρ ht hw hy, Nat.pow_zero]
    exact decide_eq_true (show 1 ≤ val ρ t y from hp)
  have hr : (threshold H t W y (0+2^k)).eval ρ = false := by
    simp [threshold, Nat.not_lt.mpr hk, Expr.eval]
  obtain ⟨j, _, _, a, b, he⟩ := pick_val ρ _ f t k 0 hl hr
  have hj : j < W := by
    by_cases h : j < W
    · exact h
    · simp [threshold, h, Expr.eval] at a
  have hc : (active H t W y j).eval ρ = true := by simp [active, Expr.eval, a, b]
  obtain ⟨h1,h2⟩ := (eval_active ρ ht hw hy j).mp hc
  exact ⟨j, hj, h1, h2, by rw [divisor, choose_val, ite_eq_left hc], he⟩

theorem threshold_depth (H W : Nat) (hy : Shallow t y d) (j : Nat) :
    (threshold H t W y j).depth ≤ d + 2*H + 4 := by
  unfold threshold
  split
  · exact depth_ule H (unit_depth _) hy
  · exact Nat.zero_le _

theorem divisor_depth (H W : Nat) (hy : Shallow t y d) (j : Nat) :
    Shallow t (divisor H t W y j) (d + 2*H + 9) := by
  have h : (active H t W y j).depth ≤ d + 2*H + 6 := by
    have h1 := threshold_depth H W hy j
    have h2 := threshold_depth H W hy (j+1)
    simp only [active, Expr.depth]
    omega
  exact choose_depth h (hy.mono (by omega)) (unit_depth _)

#print axioms divisor_valid
#print axioms leading_val
#print axioms divisor_depth

end CCV.Words.Bits
