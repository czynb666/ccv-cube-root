import CCV.ScaleCursor.Common
import CCV.ScaleCursor.Lane
import CCV.MixedCursor.Batch

namespace CCV.ScaleCursor
open BuildCursor StageCursor MixedCursor

variable (U : Alu) (D : Divider) (R : Arithmetic) {z i : Nat}

/-- Only the table strides grow with the number of indices. The same lane
    plan consumes the shared denominator in each of the three segments. -/
def arrays (m n b : E) (a : Wire) (p : Sys Fraction) : Plan (Sys Wire) :=
  let N := laneNE n b
  let one := lane U D R m n b
  chain (tabulate n N fun r => one r 0 a (p.u r)) fun u =>
  chain (tabulate n (n*N) fun r => tabulate n N fun j =>
    one r (weightE m j) a (p.A r j)) fun A =>
  chain (tabulate n (n*(n*N)) fun r => tabulate n (n*N) fun j => tabulate n N fun k =>
    one r (weightE m j + weightE m k) a (p.Q r j k)) fun Q =>
  skip ⟨u, A, Q⟩

theorem arrays_models (m n b : E) {a A p P} (ha : BusOK z i a A) (hp : PortsOK z i p P) :
    Models z i (IntsOK z i) (arrays U D R m n b a p)
      (MixedClear.arraysB (val z i n) (val z i m) (MixedClear.laneN (val z i n) (val z i b))
        (MixedClear.laneB (val z i m) (val z i n) (val z i b)) A P) := by
  dsimp only [arrays, MixedClear.arraysB]
  have hN := val_laneNE z i n b
  rw [← hN]
  refine Models.chain (R := ColsOK z i) ?_ ?_
  · exact tabulate_models (fun r => lane_models U D R m n b r 0 ha (hp.u r))
      (fun _ _ _ => (MixedClear.lane_size ..).trans hN.symm)
  intro _ _ hu
  refine Models.chain (R := GridOK z i) ?_ ?_
  · refine more (n := n) (t := laneNE n b) (fun r => ?_)
    exact tabulate_models (fun j => lane_models U D R m n b r (weightE m j) ha (hp.A r j))
      (fun _ _ _ => (MixedClear.lane_size ..).trans hN.symm)
  intro _ _ hA
  refine Models.chain (R := Table z i (GridOK z i)) ?_ ?_
  · refine more (n := n) (t := n * laneNE n b) (fun r => ?_)
    refine more (n := n) (t := laneNE n b) (fun j => ?_)
    exact tabulate_models (fun k => lane_models U D R m n b r
      (weightE m j + weightE m k) ha (hp.Q r j k))
      (fun _ _ _ => (MixedClear.lane_size ..).trans hN.symm)
  exact fun _ _ hQ => skip_models ⟨hu, hA, hQ⟩

def clearPlan (m n b : E) (p : Sys Fraction) : Plan (Wire × Sys Wire) :=
  chain (common R n b p) fun a =>
  chain (arrays U D R m n b a p) fun x => skip (a, x)

theorem clear_models (m n b : E) {p P} (hp : PortsOK z i p P) :
    Models z i (Both (BusOK z i) (IntsOK z i)) (clearPlan U D R m n b p)
      (MixedClear.clearB (val z i m) (val z i n) (val z i b) P) := by
  unfold clearPlan MixedClear.clearB
  refine (common_models R n b hp).chain fun _ _ ha => ?_
  exact (arrays_models U D R m n b ha hp).chain fun _ _ hx => skip_models ⟨ha, hx⟩

def clear : MixedCursor.Clear where
  clear := clearPlan U D R
  models := clear_models U D R

#print axioms arrays_models
#print axioms clear_models
#print axioms clear

end CCV.ScaleCursor
