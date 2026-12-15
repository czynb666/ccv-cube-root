import CCV.MixedStatic.Exact
import CCV.MixedInput.Checks

namespace CCV.MixedStatic.Checks
open Sharing MixedClear MixedCoefficients MixedSeries MixedSchedule
open MixedBridge (precision)
open MixedInput.Checks (sample read_sample legal buses)

private theorem first : 0 < degree 10 3 := by
  have h := (Bounds.truncation 10 3).2.1
  unfold MixedSchedule.bits at h
  omega

private theorem inRange {r : Nat} (h : r < 510) : (Field.A r).InRange (variables 10 3) :=
  Nat.lt_of_lt_of_le h (Nat.le_mul_of_pos_left (coords 10 3) first)

def sees (x : Bool) (p : Nat) (F : Field) (q : Fraction) :=
  let C := graph 1 10 2 0
  Entry (dagTrace C (List.ofFn (sample x).bits)) (sample x).env C.size (totalD 1 10 2)
    (precision 10 2) (F.read (ports 1 10 2) p) q

private theorem atCell {i c : Nat} {x : Bool} {F : Field} {q : Fraction}
    (hi : i < pad 10) (hc : c < 3) (hf : F.InRange (variables 10 3))
    (he : F.pick (staticRow 0 (pad 10) 0 i c (MixedInput.assembled (sample x))[i]?) = q) :
    sees x (i*3+c) F q := by
  have h := graph_row (buses x).1 (Nat.zero_le _) first hi hc hf
  dsimp only at h
  rw [he, MixedTensor.start, Nat.zero_mul, Nat.zero_add] at h
  exact h

theorem input_column (x : Bool) : sees x 6 (.A 0) (if x then fone else fzero) := by
  refine atCell (i := 2) (c := 0) (by decide) (by decide) (inRange (by decide)) ?_
  rw [MixedInput.assembled_eq (read_sample x) legal]
  simp only [sample, Encoding.Extra.Mixed.encode, Encoding.Extra.input_pack]
  cases x <;> rfl

/-- The second scalar product contributes `0/2`, not a reduced zero. -/
theorem packed (x : Bool) : sees x 18 (.A 6) ⟨2,4⟩ := by
  refine atCell (i := 6) (c := 0) (by decide) (by decide) (inRange (by decide)) ?_
  rw [MixedInput.assembled_eq (read_sample x) legal]
  simp only [sample, Encoding.Extra.Mixed.encode, Encoding.Extra.input_pack]
  cases x <;> rfl

/-- A cyclic shift sends the dependent coordinate to zero and the free one to one. -/
theorem shifted (x : Bool) : sees x 40 (.A 37) ⟨-1,1⟩ ∧ sees x 41 (.A 37) ⟨1,1⟩ := by
  refine ⟨atCell (i := 13) (c := 1) (by decide) (by decide) (inRange (by decide)) ?_,
    atCell (i := 13) (c := 2) (by decide) (by decide) (inRange (by decide)) ?_⟩
  all_goals
    rw [MixedInput.assembled_eq (read_sample x) legal]
    simp only [sample, Encoding.Extra.Mixed.encode, Encoding.Extra.input_pack]
    cases x <;> rfl

theorem erased (x : Bool) : sees x 27 (.A 24) fzero := by
  refine atCell (i := 9) (c := 0) (by decide) (by decide) (inRange (by decide)) ?_
  rw [MixedInput.assembled_eq (read_sample x) legal]
  simp only [sample, Encoding.Extra.Mixed.encode, Encoding.Extra.input_pack]
  cases x <;> rfl

#print axioms input_column
#print axioms packed
#print axioms shifted
#print axioms erased

end CCV.MixedStatic.Checks
