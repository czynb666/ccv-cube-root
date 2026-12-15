import CCV.MixedCoefficients.Bounds
import CCV.MixedTensor.Iteration

namespace CCV.MixedCoefficients
open CCV.MixedTensor CCV.MixedSeries CCV.MixedBridge CCV.Model CCV.Slots.Mix
open CCV.Congruence (state)
open CCV.Congruence.Params (degree stages)
open CCV.Lift.Mixed (net)

variable {k j n : Nat} {x : Nat → Bool} {gs : List (Gate (k+1))} {s : Store (Val (k+1))}

def stateBits (gs : List (Gate (k+1))) :=
  stageBits k (Congruence.Params.bits gs) (stages gs)

theorem stateBits_le (hk : k ≤ n) (hg : gs.length ≤ n) : stateBits gs ≤ uniformBits n :=
  uniform_bound (r := 17*gs.length) hk (by omega)
    (stages_le_cap (Nat.le_trans List.countP_le_length hg))

/-- Concrete instantiation of the integer input contract using `state_fits`.
    The simulator can supply the stored words instead of re-encoding the state. -/
theorem certify_state (hn : 3 ≤ k+1) (ok : run x gs = some s) (hj : j ≤ stages gs) :
    let nodes := (net x gs).rows
    let R := fractions (Congruence.Params.bits gs) j nodes (stateWords hn x gs j) (padded gs)
    let F := system hn (scale j) nodes (state hn x gs j) (padded gs)
    let N := degree gs * (padded gs * (k+1))
    Presents N R F ∧ SmallInput N (stateBits gs) R :=
  certify hn (Congruence.iteration hn ok hj).topo hj (fun _ hi => stored_state hn ok hj hi) _ _

theorem certify_uniform (hn : 3 ≤ k+1) (ok : run x gs = some s) (hj : j ≤ stages gs)
    (hk : k ≤ n) (hg : gs.length ≤ n) :
    let nodes := (net x gs).rows
    let R := fractions (Congruence.Params.bits gs) j nodes (stateWords hn x gs j) (padded gs)
    let F := system hn (scale j) nodes (state hn x gs j) (padded gs)
    let N := degree gs * (padded gs * (k+1))
    Presents N R F ∧ SmallInput N (uniformBits n) R := by
  have h := certify_state hn ok hj
  exact ⟨h.1, widen h.2 (stateBits_le hk hg)⟩

#print axioms stateBits_le
#print axioms certify_state
#print axioms certify_uniform

end CCV.MixedCoefficients
