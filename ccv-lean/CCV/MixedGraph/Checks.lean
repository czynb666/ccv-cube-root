import CCV.MixedGraph.Main
import CCV.MixedInput.Checks

namespace CCV.MixedGraph.Checks
open MixedInput.Checks
open Encoding.Extra.Mixed (Data encode execute)

/-- Check the physical readout by transport through the proved semantics.
    The sample includes a consumed plane port and two Boolean outputs. -/
theorem sample_readout (x : Bool) :
    let z := solve (k := 2) (by decide) 1 10 (List.ofFn (sample x).bits)
    z.bind (fun f => f 10) = some (.plane (if x then .atom 1 else .bot)) ∧
    z.bind (fun f => f 16) = some (.bit (!x)) ∧ z.bind (fun f => f 17) = some (.bit true) := by
  have h : solve (k := 2) (by decide) 1 10 (List.ofFn (sample x).bits) =
      MixedInput.interpret (a := 2) (by decide) (sample x) := by
    rw [solve_data,MixedInput.interpret_eq]
  rw [h]
  exact values x

private theorem reject_data {m P : Nat} {b : Data m P 3} (h : MixedInput.ok b = false) :
    solve (k := 2) (by decide) m P (List.ofFn b.bits) = none := by
  rw [solve_data,(MixedInput.flag_reject b).mp h,Option.map_none]

theorem illegal :
    let x : Fin 0 → Bool := fun _ => false
    let bad := fun b : Data 0 2 3 => solve (k := 2) (by decide) 0 2 (List.ofFn b.bits) = none
    bad (encode x vacant (by unfold Encoding.Extra.Mixed.Covered Encoding.Extra.Mixed.Bounded; decide +kernel)) ∧
    bad (encode x collision (by unfold Encoding.Extra.Mixed.Covered Encoding.Extra.Mixed.Bounded; decide +kernel)) ∧
    bad (encode x reuse (by unfold Encoding.Extra.Mixed.Covered Encoding.Extra.Mixed.Bounded; decide +kernel)) :=
  ⟨reject_data rejects.1,reject_data rejects.2.1,reject_data rejects.2.2⟩

theorem malformed :
    let b : Data 0 1 3 := ⟨fun _ => true⟩
    solve (k := 2) (by decide) 0 1 (List.ofFn b.bits) = none := reject_data garbage

theorem wrong_length : solve (k := 2) (by decide) 0 0 [true] = none :=
  (reject_iff _ _ _ _).mpr (.inl (by decide))

theorem empty_network : solve (k := 2) (by decide) 0 0 [] = some (fun _ => none) := by
  let ds : Encoding.Extra.Mixed.Rows 0 3 := fun i => Fin.elim0 i
  let x : Fin 0 → Bool := fun i => Fin.elim0 i
  have hc : Encoding.Extra.Mixed.Covered 0 ds := fun i => Fin.elim0 i
  have he : List.ofFn (encode x ds hc).bits = [] := rfl
  rw [← he, solve_encode]
  rfl

#print axioms sample_readout
#print axioms illegal
#print axioms malformed
#print axioms wrong_length
#print axioms empty_network

end CCV.MixedGraph.Checks
