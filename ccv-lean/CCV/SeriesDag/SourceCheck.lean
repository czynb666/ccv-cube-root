import CCV.SeriesDag.Source

namespace CCV.SeriesDag
open Sharing

/-- The first two rows are separate loads of one bit. The first mean uses
    the two reciprocal rows, and both comparator constants remain low. -/
theorem source_shared_check :
    let p := sourceB 1 [.input 0, .input 0, .cmp 0 2]
    let C := fromInputs 1 p
    let a := (p 1).out
    C.size = 4 ∧ C.gate 3 = .bin .nand 0 0 ∧
      a.plus 0 = 0 ∧ a.plus 1 = 0 ∧ a.minus 0 = 3 ∧ a.minus 1 = 3 ∧
      C.eval [true] (a.minus 0) = false ∧ C.eval [false] (a.minus 0) = true ∧
      a.inv 2 0 = 2 ∧ a.inv 3 1 = 2 ∧
      a.lhs 4 2 = 2 ∧ a.lhs 4 3 = 1 ∧ a.rhs 4 2 = 1 ∧ a.rhs 4 3 = 2 ∧
      a.minus 6 = 2 ∧ a.minus 10 = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem source_empty_check :
    let p := sourceB 0 [.pad, .input 17, .const true, .copy 4, .neg 6]
    let C := fromInputs 0 p
    let a := (p 0).out
    C.size = 2 ∧ C.eval [] (a.minus 0) = true ∧ C.eval [] (a.plus 1) = true ∧
      C.eval [] (a.inv 2 1) = true ∧ C.depth (a.inv 2 1) = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

#print axioms source_shared_check
#print axioms source_empty_check

end CCV.SeriesDag
