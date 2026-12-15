import CCV.MixedSeries.Direct
import CCV.MixedSeries.Fractions
import CCV.Spin.Grid

namespace CCV.MixedSeries
open Words

def nearest (g : Nat) (a : Fraction) := roundGrid a.num a.den g ((a.num * (g : Int)).natAbs / a.den)

variable {a c : Fraction} {x : Rat}

private theorem cross (ha : Represents a x) (hc : Represents c x) :
    a.num * (c.den : Int) = c.num * (a.den : Int) := by
  apply cast_inj
  rw [Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_natCast,← ha.2,← hc.2]
  grind

theorem errors (ha : Represents a x) (hc : Represents c x) (g : Nat) (i : Int) :
    gridError a.num a.den g i * c.den = gridError c.num c.den g i * a.den := by
  have h : (a.num * (g : Int) - i * (a.den : Int)) * (c.den : Int) =
      (c.num * (g : Int) - i * (c.den : Int)) * (a.den : Int) := by
    have := congrArg (· * (g : Int)) (cross ha hc)
    grind
  simpa only [gridError, Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs h

private theorem tie (ha : Represents a x) (hc : Represents c x) (g : Nat) :
    gridError a.num a.den g (nearest g c) = gridError a.num a.den g (nearest g a) := by
  refine Nat.le_antisymm ?_ (roundGrid_nearest ha.1 rfl _)
  apply Nat.le_of_mul_le_mul_right _ hc.1
  rw [errors ha hc, errors ha hc]
  exact Nat.mul_le_mul_right _ (roundGrid_nearest hc.1 rfl _)

/-- This also handles ties on the negative half-grid, where a proof using
    only the weak half-unit error estimate would leave two answers. -/
theorem nearest_eq (ha : Represents a x) (hc : Represents c x) (g : Nat) :
    nearest g a = nearest g c := by
  by_cases h : nearest g a = nearest g c
  · exact h
  have h1 : (nearest g a).natAbs = (nearest g c).natAbs + 1 :=
    (roundGrid_tie_away ha.1 rfl (Ne.symm h) (tie ha hc g)).2
  have h2 : (nearest g c).natAbs = (nearest g a).natAbs + 1 :=
    (roundGrid_tie_away hc.1 rfl h (tie hc ha g)).2
  omega

theorem nearest_code (ha : Represents a x) (g : Nat) : nearest g a = Spin.Grid.code g x :=
  nearest_eq ha (Fraction.rep x) g

example : nearest 2 ⟨-21,12⟩ = -4 := by decide
example : nearest 2 ⟨21,12⟩ = 4 := by decide
example : nearest 5 ⟨0,72⟩ = 0 := by decide

#print axioms nearest_eq
#print axioms nearest_code

end CCV.MixedSeries
