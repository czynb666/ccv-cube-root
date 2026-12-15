import CCV.Pressure.Order

namespace CCV.Pressure

open Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] {R : K}

-- A root at least one forces the same at each earlier level. Thus the
-- one-step estimate is needed only when both endpoints are at least one.
private theorem four_steps {g : Ops K} (tr : Transport R g) (h : 1 < R)
    (drop : ∀ x : K, 1 ≤ x → 1 ≤ g.meet x x →
      54 * (g.meet x x - 1) ≤ 27 * (x - 1) - 2 * (R - 1)) :
    treeValue g R 4 < 1 := by
  let t := treeValue g R
  have valid (n : Nat) : Valid R (t n) := by
    induction n with
    | zero => exact ⟨show 0 < R by grind, Std.le_refl R⟩
    | succ _ ih => exact tr.meet ih ih
  have back (n : Nat) (hn : 1 ≤ t (n + 1)) : 1 ≤ t n ∧
      54 * (t (n + 1) - 1) ≤ 27 * (t n - 1) - 2 * (R - 1) := by
    have prev : 1 ≤ t n := Std.not_lt.mp fun hl =>
      Std.not_lt.mpr hn (tr.finish (valid n) (valid n) (.inl hl))
    exact ⟨prev, drop _ prev hn⟩
  apply Std.not_le.mp
  intro h4
  obtain ⟨h3, d4⟩ := back 3 h4
  obtain ⟨h2, d3⟩ := back 2 h3
  obtain ⟨h1, d2⟩ := back 1 h2
  obtain ⟨_, d1⟩ := back 0 h1
  have init : t 0 = R := rfl
  grind

theorem scalar_small (tr : Transport R (scalar R)) (h : 1 < R) (u : R ≤ 12) :
    treeValue (scalar R) R 4 < 1 := by
  apply four_steps tr h
  intro x hx _
  have diag : 2 * (scalar R).meet x x * R = x * R + 1 := by
    simp only [scalar]
    grind
  have gap := nn_mul (show 0 ≤ R - 1 by grind) (show 0 ≤ 27 - 2 * R by grind)
  apply (cancel_le (show 0 < R by grind)).mp
  grind

private theorem corrected_diag (h : 1 < R) {x : K} (hx : 1 ≤ x) :
    (corrected R).meet x x * (6 * R * R + x * R + 2) = 3 * R * (x * R + 2) := by
  let a := x * x / (x + x) + 1 / R
  change a / (1 + 1 / 3 * a / R) * _ = _
  have num : a * (2 * R) = x * R + 2 := by grind
  have den : 6 * R * R + x * R + 2 = (1 + 1 / 3 * a / R) * (6 * R * R) := by grind
  have ne : 1 + 1 / 3 * a / R ≠ 0 := by
    have hr : 0 < R := by grind
    have hrr := pos_mul hr hr
    have hxr := pos_mul (show 0 < x by grind) hr
    grind
  rw [den, ← Semiring.mul_assoc, Field.div_mul_cancel ne]
  grind

theorem corrected_small (tr : Transport R (corrected R)) (h : 1 < R) (u : R ≤ 12) :
    treeValue (corrected R) R 4 < 1 := by
  apply four_steps tr h
  intro x hx hy
  have hr : 0 < R := by grind
  have hr2 := pos_mul hr hr
  have diag := corrected_diag h hx
  have hxr := mul_le_r hx (show 0 ≤ R by grind)
  -- In the cleared identity, y * (x * R + 2) ≥ R + 2 for y = meet x x ≥ 1.
  have lower := mul_le_r hy (show 0 ≤ x * R + 2 by grind)
  -- The remaining quadratic is 6 * (R - 1) * (12 - R) + 3 * R + 18.
  have inside := nn_mul (show 0 ≤ R - 1 by grind) (show 0 ≤ 12 - R by grind)
  have gap := nn_mul (show 0 ≤ R - 1 by grind) (show 0 ≤ 81 * R - 54 - 6 * R * R by grind)
  apply (cancel_le hr2).mp
  grind

#print axioms scalar_small
#print axioms corrected_small

end CCV.Pressure
