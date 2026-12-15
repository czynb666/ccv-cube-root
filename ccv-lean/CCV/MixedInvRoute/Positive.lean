import CCV.MixedInvRoute.Base
import CCV.MixedBridge.Step

namespace CCV.MixedInvRoute
open MixedBridge MixedSchedule Spin
open MixedInput (assembled ok)
open MixedCoefficients (Stored good_load mdet stage_divisors)

variable {m P k i a j : Nat} {b : Encoding.Extra.Mixed.Data m P (k+1)}

private theorem parent_lt_length (ht : Lift.Topo (assembled b))
    (hi : (assembled b)[i]? = some (.un .inv a)) : a < (assembled b).length :=
  Nat.lt_trans (ht i _ hi a (by simp [Lift.Row.refs])) (List.getElem?_eq_some_iff.mp hi).1

theorem parent_lt_pad (hok : ok b = true) (hi : (assembled b)[i]? = some (.un .inv a)) :
    a < pad P := by
  have ht := (front_schedule (MixedInput.accepted hok).2.1 hok).topo
  exact Nat.lt_of_lt_of_le (parent_lt_length ht hi) (row_capacity hok)

/-- The inactive branch stores the identity at exactly the old tape's scale. -/
theorem unit_positive {p W : Nat} (hp : p ≤ W) :
    Stored p W (unitWords k p) (Coordinates.encode (scalar 1)) ∧
    0 < (MixedCoefficients.load p (unitWords k p)).a.num ∧
    0 < (mdet (MixedCoefficients.load p (unitWords k p))).num := by
  have hu : Stored p W (unitWords k p) (Coordinates.encode (scalar 1)) := by
    refine ⟨⟨?_, Nat.pow_le_pow_right (by decide) hp⟩, fun _ => ⟨?_, Nat.zero_le _⟩⟩
    · exact (Rat.one_mul _).trans (Series.radix_cast p).symm
    · exact (Rat.zero_mul _).trans Rat.intCast_zero.symm
  have hg := good_load hu
  rw [Coordinates.recover (Spin.centered_scalar 1)] at hg
  have h1 : (0 : Rat) < 1 := by decide
  refine ⟨hu, hg.a.num_pos h1, hg.det.num_pos ?_⟩
  rw [Spin.det_scalar]
  exact Rat.mul_pos h1 h1

/-- Only an active inverse reads a genuine parent. A padded candidate can
    therefore never contribute a zero divisor to the inverse kernel. -/
theorem safe_positive {bit : Bool} (hn : 3 ≤ k+1) (hok : ok b = true) (hj : j ≤ stages P)
    (ha : a < pad P) (hbit : bit = true → (assembled b)[i]? = some (.un .inv a)) :
    let p := MixedSchedule.bits P (k+1)
    let w := if bit then rowWords (realTape hn b j) a else unitWords k p
    ∃ y, Stored p (width P (k+1)) w y ∧ 0 < (MixedCoefficients.load p w).a.num ∧
      0 < (mdet (MixedCoefficients.load p w)).num := by
  cases bit with
  | false =>
    have hp : MixedSchedule.bits P (k+1) ≤ width P (k+1) := by unfold width; omega
    exact ⟨_, unit_positive (k := k) hp⟩
  | true =>
    have hs := old_stage hn (integer_correct hn P) hok hj
    have hi := parent_lt_length hs.topo (hbit rfl)
    have hu := row_stored (realTape hn b j) ha
    exact ⟨_, hu, stage_divisors (u := rowWords (realTape hn b j)) hs hi hu⟩

#print axioms parent_lt_pad
#print axioms unit_positive
#print axioms safe_positive

end CCV.MixedInvRoute
