import CCV.BuildCursor.Wiring
import CCV.StageCursor.Operators

namespace CCV.AluCursor
open BuildCursor StageCursor

theorem low_spec : ShiftSpec low Sharing.lowB := fun {_ _} w k {_ _} hx => low_models w k hx
theorem drop_spec : ShiftSpec drop Sharing.dropB := fun {_ _} w k {_ _} hx => drop_models w k hx
theorem push_spec : ShiftSpec pushWord Sharing.pushB := fun {_ _} w k {_ _} hx => pushWord_models w k hx

/-- The shifted row is supported on `[k,k+w)`, even for a row outside
    the table. Its other outputs all alias the row's own literal. -/
theorem partial_support (z i : Nat) (w k b : E) (x y : Wire) (j : Nat) :
    wireVal z i (partialRow w k x y b).out j =
      if val z i k ≤ j ∧ j < val z i k + val z i w then val z i b + 1 + (j - val z i k)
      else val z i b := by
  have self (a : Wire) : BusOK z i a (wireVal z i a) := fun _ => rfl
  rw [(partialRow_models w k (self x) (self y) b).out j]
  simp only [Sharing.shiftedPartialB, Sharing.seqB, Sharing.partialRowB]
  by_cases h : j < val z i k + val z i w <;>
    simp only [h, and_true, and_false, ite_true, ite_false] <;> rfl

#print axioms partial_support

end CCV.AluCursor
