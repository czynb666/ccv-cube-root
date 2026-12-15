import CCV.Slots.Evaluate
import CCV.Slots.Equations

namespace CCV.Slots

open CCV.Ball CCV.Spin CCV.Lift CCV.Model

namespace Mix

variable {m : Nat} (hn : 3 ≤ m+1) {x : Nat → Bool} {gs : List (Gate (m+1))}
    {s : Store (Val (m+1))}

/-- Every actual stage of the compiled graph satisfies the finite quadratic
    equations, with an independent endpoint and the dimension-free tail. -/
theorem frozen_rows (ok : run x gs = some s) {j : Nat} (hj : j ≤ steps gs) :
    let rs := (Lift.Mixed.net x gs).rows
    let L := last (bits x gs)
    let g := 2^bits x gs
    let D : Rat := 2^(steps gs+2)
    let y := iterate hn rs L g j
    let a := tables hn (scale j) rs y L
    Equations hn (scale j) rs y a ∧
      ∀ i, i < rs.length →
        Near (4*D*(1/4)^(L+1)) ((rep hn).op (ends hn (scale j) rs y i)) ((rep hn).op (a i).value) ∧
        Near (2*(rs.length : Rat)*D^2*spent m g (steps gs) j)
          ((rep hn).op (Coordinates.decode (y i))) ((rep hn).op (exactAt hn (scale j) rs i)) ∧
        ∀ k, 0 < k → k ≤ L → Err (D*2^k) ((rep hn).op ((a i).coeff k)) := by
  have H := (schedule hn ok).stage hj
  exact ⟨H.equations, fun _ hi => ⟨H.tail hi, H.center hi, (H.estimate hi).coeff⟩⟩

end Mix

#print axioms project_shift
#print axioms lift_pos
#print axioms source_inv
#print axioms lift_mul
#print axioms lift_constant
#print axioms lift_invCoeff
#print axioms invPair_coeff
#print axioms Table.inverse_lift
#print axioms Table.frozen_inverse
#print axioms Table.equation_iff
#print axioms Table.tail_identity
#print axioms Aligned.coords
#print axioms Kraus.relabel
#print axioms Mix.linear_kraus
#print axioms Mix.binary_kraus
#print axioms Mix.admissible
#print axioms Mix.spectra_at
#print axioms Mix.initial_residual
#print axioms Mix.Stage.chain
#print axioms Mix.Stage.advance_residual
#print axioms Mix.Equations.unique
#print axioms Mix.Equations.tail
#print axioms Mix.Schedule.accurate
#print axioms Mix.frozen_rows
#print axioms Mix.solve_eq

end CCV.Slots
