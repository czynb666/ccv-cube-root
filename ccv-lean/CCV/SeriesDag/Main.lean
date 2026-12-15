import CCV.SeriesDag.Address
import CCV.SeriesDag.Checks
import CCV.SeriesDag.GraphCheck

namespace CCV.SeriesDag

namespace Encoded
open Sharing Model RowLayout

/-- Read only fixed physical gates of a single DAG. No host-side traversal
    of the encoded syntax or the port address table is needed. -/
def observe (w n m cap : Nat) (xs : List Bool) : Option (Nat → Option Bool) :=
  let y := (graph w n m cap).eval xs
  if y (flag w n m) then some (fun p =>
    if p < 2*n ∧ y (present w n m p) = true then some (y (valuePin w n m cap p)) else none)
  else none

theorem observe_eq {w n : Nat} {desc : List Bool} (hw : desc.length = n * Encoding.stride w)
    (ext : List Bool) (cap : Nat) :
    observe w n ext.length cap (desc ++ ext) = read w n cap desc ext := by
  have he : values w n ext.length cap = valuePin w n ext.length cap := funext (values_eq _ _ _ _)
  simp only [observe, read, hw, true_and]
  split
  · apply congrArg some
    funext p
    rw [ports, he]
  · rfl

/-- One exponent covers all input shapes and all capacities. Correctness
    includes rejection and empty ports, not just present values on legal tapes. -/
theorem fixed_family : ∃ k, ∀ w n m cap,
    let C := graph w n m cap
    let L := inputs w n m
    let d := (4097 * Capacity.blocks cap) * (depthFactor * Replay.sizeBits L ^ 3)
    C.inputs = L ∧ C.size ≤ (L+2)^k ∧
      (flag w n m < C.size ∧ C.depth (flag w n m) ≤ d) ∧
      DivBus C (2*n) d (present w n m) ∧ DivBus C (2*n) d (valuePin w n m cap) ∧
      ∀ desc ext : List Bool, desc.length = n * Encoding.stride w → ext.length = m →
        ∀ out, observe w n m cap (desc ++ ext) = some out ↔
          ∃ gs, Encoding.decodeBits w n desc = some gs ∧ Encoding.Inputs m gs ∧
            gs.countP BGate.isCmp ≤ cap ∧ ∃ s, bRun (Encoding.codeInput ext) gs = some s ∧
              s.out = out := by
  obtain ⟨k,hk⟩ := graph_polynomial
  refine ⟨k,?_⟩
  intro w n m cap C L d
  obtain ⟨hf,hp,hv⟩ := graph_depth_polylog w n m cap
  rw [show values w n m cap = valuePin w n m cap from funext (values_eq _ _ _ _)] at hv
  refine ⟨(graph_size w n m cap).1,hk w n m cap,hf,hp,hv,?_⟩
  intro desc ext hw hm out
  rw [← hm, observe_eq hw, read_iff]

end Encoded

#print axioms eval_spec
#print axioms eval_computes
#print axioms binary_block
#print axioms compile_binary
#print axioms tape_correct
#print axioms tapeDag_poly
#print axioms binaryD_cubic
#print axioms compile_ports
#print axioms Dynamic.compile_program
#print axioms Encoded.graph_built
#print axioms Encoded.graph_polynomial
#print axioms Encoded.graph_depth_polylog
#print axioms Encoded.read_eq
#print axioms Encoded.fixed_family
#print axioms Encoded.realizes_iff
#print axioms Encoded.Check.comparator
#print axioms Checks.varying_inputs

end CCV.SeriesDag
