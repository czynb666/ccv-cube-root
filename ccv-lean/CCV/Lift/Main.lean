import CCV.Lift.Audit
import CCV.Lift.Solve

namespace CCV.Lift

open CCV.Model

/- Two loads of the same bit, a consuming alias, and a discarded output.
The threshold query below is evaluated on the actual rational row list. -/
private def booleanExample : List BGate :=
  [.input 0, .input 0, .neg 2, .cmp 0 4, .copy 7, .drop 6, .pad]

example : let n := Scalar.net (fun _ => true) booleanExample
    n.rows.length = 14 ∧ n.ports.used = [2,0,4,7,6] ∧
    n.ports.out 6 = some 8 ∧ n.ports.out 7 = some 13 ∧ n.ports.out 8 = some 13 ∧
    n.ports.out 9 = none := by decide

example : Scalar.answer 1 (fun _ => true) booleanExample 6 = some false := by
  decide +kernel

example : Scalar.answer 1 (fun _ => true) booleanExample 8 = some true := by
  decide +kernel

example : (Scalar.solve (fun _ => false) [.input 0, .cmp 0 0]).isNone := by decide
example : (Scalar.solve (fun _ => false) [.input 0, .copy 0, .neg 0]).isNone := by decide
example : (Scalar.solve (fun _ => false) [.pad]).isSome := by decide

/- The split direction differs from both pack labels. The second split
port and the copied comparator output remain in the address archive. -/
private def mixedExample : List (Gate 3) :=
  [.input 0, .const false, .pack 0 1 0 2, .perm id 4, .split 2 6, .cmp 8 9, .drop 10, .copy 11]

example : (check mixedExample).isSome := by decide
example : let n := Mixed.net (fun _ => true) mixedExample
    n.rows.length = 47 ∧ n.ports.used = [0,2,4,6,8,9,10,11] ∧
    n.ports.out 8 = some 22 ∧ n.ports.out 9 = some 29 ∧
    n.ports.out 11 = some 46 ∧ n.ports.out 14 = some 46 := by decide
example : (run (fun _ => true) mixedExample).bind (fun s => s.out 14) = some (.bit true) :=
  by decide

#print axioms compile_correct
#print axioms compile_owners
#print axioms Certified.equation
#print axioms Certified.initial
#print axioms Scalar.history
#print axioms Scalar.port_gap
#print axioms Scalar.solve_eq
#print axioms Mixed.history
#print axioms Mixed.all_ports
#print axioms Mixed.coarse_peak
#print axioms Mixed.solve_eq

end CCV.Lift
