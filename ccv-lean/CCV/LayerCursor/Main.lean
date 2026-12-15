import CCV.LayerCursor.Outputs
import CCV.LayerCursor.Ports
import CCV.LayerCursor.Format

/-!
`Lift.program` recompiles a fixed source loop once, uniformly in the
number of copies. `Machine` combines it with the exact depth expression
and a port-address machine at one word width. `Packed` uses a single
shape for all physical input lengths and capacities.

`Packed.Complete` concerns only the original `Encoded.graph`. It is an
explicit premise, not established here. `Machine.real_pair` and the
header and address results do not require this premise.
-/

namespace CCV.LayerCursor

#print axioms Recode.spec
#print axioms Lift.spec
#print axioms Lift.uniform
#print axioms Lift.exact_peak
#print axioms Depth.eval_formula
#print axioms Address.eval_selector
#print axioms Machine.layout
#print axioms Machine.address
#print axioms Machine.parents
#print axioms Machine.binary_zero
#print axioms Machine.input
#print axioms Machine.one_hop
#print axioms Machine.real_pair
#print axioms Machine.uniform
#print axioms Machine.read_original
#print axioms Machine.execution
#print axioms Machine.space
#print axioms Normalize.graph
#print axioms Packed.represents
#print axioms Packed.bits
#print axioms Packed.split_runs
#print axioms Packed.selector_eq
#print axioms Packed.complete_of_rest
#print axioms Packed.requests
#print axioms Packed.generators
#print axioms Packed.solve_eq
#print axioms Packed.solve_iff
#print axioms Packed.reject_iff
#print axioms Packed.outputs
#print axioms Packed.space
#print axioms Packed.specified

end CCV.LayerCursor
