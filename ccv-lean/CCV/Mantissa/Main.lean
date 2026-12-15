import CCV.Mantissa.Inputs
import CCV.Mantissa.Size
import CCV.Mantissa.Ports

namespace CCV.Mantissa
open Words Words.Bits Sharing Defect

/-- Hardware result and resource bound with the series block charged separately. -/
theorem scalar_result {G : Net} {m h base cost depth : Nat} {xs : List Bool} {emit : Engine}
    (hg : Ordered G m) (hh : Half G m)
    (hp : SeriesBlock xs base G m (bits m h) emit cost depth) :
    let p := circuitB G m h emit
    let C := fromInputs base p
    let r := (p base).out
    Built (inputsDag base) p (circuitN m h cost) ∧
      DivBus C m (h*depth + (h+1)*(1184 * (16 * rounds (D m h))^3)) r ∧
      ∀ i, i < m → C.eval xs (r i) = decide (1 < approx G m h i) := by
  obtain ⟨hb,hr,he⟩ := compile_circuit hg hh hp
  exact ⟨hb,fun i hi => ⟨(hr i hi).1,Nat.le_trans (hr i hi).2 (circuitD_cubic m h depth)⟩,he⟩

#print axioms stored_inputs
#print axioms fixed_inputs
#print axioms half_inputs
#print axioms half_value
#print axioms fraction_inputs
#print axioms fraction_value
#print axioms compile_weights
#print axioms compile_step
#print axioms compile_advance
#print axioms computes_of_series
#print axioms compile_bank
#print axioms compile_ports
#print axioms scalar_result
#print axioms temporary_widths
#print axioms span_bound
#print axioms compiled_poly
#print axioms circuitD_polylog

end CCV.Mantissa
