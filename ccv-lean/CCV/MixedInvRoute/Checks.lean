import CCV.MixedInvRoute.Layered
import CCV.MixedInput.Checks

namespace CCV.MixedInvRoute.Checks
open MixedSchedule MixedCoefficients
open MixedInput (assembled assembled_eq)
open MixedInput.Checks (sample buses read_sample legal)
open MixedBridge (realTape precision)
open MixedOut.Standalone (pins)

private theorem dim : 3 ≤ 2+1 := Nat.le_refl _

theorem sample_inv (x : Bool) : (assembled (sample x))[14]? = some (.un .inv 13) := by
  rw [assembled_eq (read_sample x) legal]
  cases x <;> rfl

private theorem orders : 1 < degree 10 3 := by
  have h := (Bounds.truncation 10 3).2.1
  unfold bits at h
  omega

def read (x : Bool) (j t : Nat) (q : Col) :=
  let p := MixedTensor.start (pad 10) 2 t 14
  let f := realTape dim (sample x) j
  MixedKernel.observe (layered 1 10 2) (pins (sample x) f) (precision 10 2)
    (q.get (outlets 1 10 2) p)

private theorem at_column (x : Bool) {j t : Nat} (hj : j ≤ stages 10) (ht : t ≤ 1)
    (q : Col) (hq : q.InRange 510) :
    read x j t q = q.read (row j (oldParent dim (sample x) j) (pad 10) t 14 0
      (some (.un .inv 13))) := by
  have hn : 510 ≤ variables 10 3 := Nat.le_mul_of_pos_left (coords 10 3) (Nat.zero_lt_of_lt orders)
  have hq' : q.InRange (variables 10 3) := by
    cases q with
    | A => exact Nat.lt_of_lt_of_le hq hn
    | Q => exact ⟨Nat.lt_of_lt_of_le hq.1 hn,Nat.lt_of_lt_of_le hq.2 hn⟩
  exact (layered_column dim (buses x).1 hj (Nat.lt_of_le_of_lt ht orders)
    (by decide : 14 < pad 10) (by decide : 0 < 2+1) q hq').trans (target_inv (sample_inv x))

/-- Row 14 uses row 13. Its degree-one linear term uses the exact old
    inverse, whereas the degree-two term reads the two scalar basis vectors. -/
theorem hits (x : Bool) {j : Nat} (hj : j ≤ stages 10) :
    let p := oldParent dim (sample x) j 13
    read x j 0 (.A 39) = mcoord (mkernel p (mbasis 2 0) (minv p)) 0 ∧
    read x j 1 (.Q 39 42) = mcoord (mkernel p (mbasis 2 0) (mbasis 2 0)) 0 := by
  exact ⟨at_column x hj (by decide : 0 ≤ 1) (.A 39) (by unfold Col.InRange; decide),
    at_column x hj (by decide : 1 ≤ 1) (.Q 39 42) (by unfold Col.InRange; decide)⟩

/-- A padded first row, swapped arguments, wrong second row, and a
    quadratic request at the first order all give the canonical 0/1. -/
theorem misses (x : Bool) {j : Nat} (hj : j ≤ stages 10) :
    read x j 0 (.A 507) = fzero ∧ read x j 1 (.Q 42 39) = fzero ∧
    read x j 1 (.Q 39 39) = fzero ∧ read x j 0 (.Q 39 42) = fzero := by
  exact ⟨at_column x hj (by decide : 0 ≤ 1) (.A 507) (by unfold Col.InRange; decide),
    at_column x hj (by decide : 1 ≤ 1) (.Q 42 39) (by unfold Col.InRange; decide),
    at_column x hj (by decide : 1 ≤ 1) (.Q 39 39) (by unfold Col.InRange; decide),
    at_column x hj (by decide : 0 ≤ 1) (.Q 39 42) (by unfold Col.InRange; decide)⟩

#print axioms sample_inv
#print axioms hits
#print axioms misses

end CCV.MixedInvRoute.Checks
