import CCV.MixedTensor.Readout
import CCV.Congruence.Solve

namespace CCV.MixedTensor

open CCV.Model CCV.Lift.Mixed CCV.MixedSeries CCV.Slots.Mix
open CCV.Congruence (state)
open CCV.Congruence.Params (degree grid stages)

variable {k j : Nat} {x : Nat → Bool} {gs : List (Gate (k+1))} {s : Store (Val (k+1))}

/-- The usual gate budget with one dummy row in the empty case. -/
def padded {n : Nat} (gs : List (Gate n)) := max 1 (17 * gs.length)

theorem padded_pos (gs : List (Gate (k+1))) : 0 < padded gs := by unfold padded; omega

theorem padded_bound (x : Nat → Bool) (gs : List (Gate (k+1))) :
    (net x gs).rows.length ≤ padded gs :=
  Nat.le_trans (row_bound x gs) (Nat.le_max_right _ _)

theorem iteration (hn : 3 ≤ k+1) (ok : run x gs = some s) (hj : j ≤ stages gs) :
    let nodes := (net x gs).rows
    let y := state hn x gs j
    let L := degree gs
    let m := padded gs * (k+1)
    let F := system hn (scale j) nodes y (padded gs)
    let z := flat (padded gs) nodes.length (tables hn (scale j) nodes y L)
    Ordered m (L*m) F ∧ Solution (L*m) F z :=
  stage (Congruence.iteration hn ok hj) (padded_pos gs) (padded_bound x gs)

theorem iteration_update (hn : 3 ≤ k+1) (ok : run x gs = some s) (hj : j ≤ stages gs)
    {z : Series.Seq} (hz : Solution (degree gs * (padded gs * (k+1)))
      (system hn (scale j) (net x gs).rows (state hn x gs j) (padded gs)) z) :
    update (degree gs) (grid gs) (padded gs) (net x gs).rows.length (state hn x gs j) z =
      state hn x gs (j+1) := by
  rw [state]
  exact update_solution (Congruence.iteration hn ok hj) (padded_pos gs) (padded_bound x gs) hz

#print axioms iteration
#print axioms iteration_update

end CCV.MixedTensor
