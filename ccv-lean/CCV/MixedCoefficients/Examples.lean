import CCV.MixedCoefficients.System

namespace CCV.MixedCoefficients.Examples
open CCV.Slots.Mix CCV.MixedSeries

private def nodes : List (Node 3) := [.src .high, .bin .add 0 0, .un .inv 1, .src .low]

-- At grid exponent one, the old parent is 2I and the saved output is 7I.
private def old (i : Nat) : WordsIn 2 :=
  (if i = 1 then 4 else if i = 2 then 14 else 2, fun _ => 0)

private def R := fractions 1 1 nodes old 5

theorem sources : (R.u 0).num = 9 ∧ (R.u 0).den = 8 ∧ (R.u 15).num = 0 ∧
    (R.u 9).num = -8 ∧ (R.u 9).den = 9 ∧ (R.u 24).num = 8 := by decide +kernel

theorem repeated_and_pad : (R.A 3 0).num = 2 ∧ (R.A 3 0).den = 1 ∧
    (R.A 19 16).num = 2 ∧ (R.Q 28 3 6).num = 0 ∧ (R.Q 28 3 6).den = 1 := by decide +kernel

private def ratio (q : Fraction) (a : Int) (b : Nat) : Prop :=
  0 < q.den ∧ q.num * b = a * q.den

theorem inverse_head : ratio (R.A 6 3) (-1) 4 ∧ 4 < (R.A 6 3).den ∧
    (R.Q 6 3 6).num = 0 ∧ (R.Q 6 3 6).den = 1 := by
  unfold ratio
  decide +kernel

theorem directed : ratio (R.Q 21 3 6) (-1) 2 ∧ (R.Q 21 6 3).num = 0 ∧
    ratio (R.Q 21 4 7) (-3) 2 ∧ ratio (R.Q 21 4 8) (-3) 4 := by
  unfold ratio
  decide +kernel

theorem signed_and_zero : (finv ⟨-4,8⟩).num = -8 ∧ (finv ⟨-4,8⟩).den = 4 ∧
    (finv ⟨0,8⟩).num = 0 ∧ (finv ⟨0,8⟩).den = 1 := by decide +kernel

#print axioms sources
#print axioms repeated_and_pad
#print axioms inverse_head
#print axioms directed
#print axioms signed_and_zero

end CCV.MixedCoefficients.Examples
