import CCV.ScaleCursor.Scale
import CCV.ScaleCursor.Dot

namespace CCV.ScaleCursor
open BuildCursor StageCursor MixedCursor

variable (U : Alu) (R : Arithmetic) {z i : Nat}

def cell (m L b p w : E) (a : Wire) (x f : Cols) (den g : Wire) (j : E) : Plan Wire :=
  chain (tabulate (L+1) (scaleNE m L b p w) (coeff U R m L b p w a j))
    (finish U R m L b p w x f den g j)

theorem cell_models (m L b p w j : E) {a A x X f F den Y g G} (ha : BusOK z i a A)
    (hx : ColsOK z i x X) (hf : ColsOK z i f F) (hd : BusOK z i den Y) (hg : BusOK z i g G) :
    Models z i (BusOK z i) (cell U R m L b p w a x f den g j)
      (MixedTail.cellB (val z i m) (val z i L) (val z i b) (val z i p) (val z i w)
        A X F Y G (val z i j)) := by
  dsimp only [cell, MixedTail.cellB]
  have hn := val_scaleNE z i m L b p w
  rw [← hn]
  refine Models.chain (R := ColsOK z i) ?_ fun _ _ hc =>
    finish_models U R m L b p w j hx hf hd hg hc
  exact tabulate_models (fun t => coeff_models U R m L b p w j t ha)
    (fun _ _ _ => (MixedTail.coeffB_size ..).trans hn.symm)

/-- The denominator and the grid are allocated even for an empty output table. -/
def advance (m L b p w : E) (a : Wire) (x f : Cols) : Plan Cols :=
  chain (denom U R m L b p w a) fun y =>
  chain (U.unit (tempE m L b p w) p) fun g =>
  tabulate m (cellNE m L b p w) (cell U R m L b p w a x f y g)

theorem advance_models (m L b p w : E) {a A x X f F} (ha : BusOK z i a A)
    (hx : ColsOK z i x X) (hf : ColsOK z i f F) :
    Models z i (ColsOK z i) (advance U R m L b p w a x f)
      (MixedTail.advanceB (val z i m) (val z i L) (val z i b) (val z i p) (val z i w) A X F) := by
  unfold advance MixedTail.advanceB
  refine (denom_models U R m L b p w ha).chain fun _ _ hd => ?_
  rw [← val_tempE z i m L b p w]
  refine (U.unit_models (tempE m L b p w) p).chain fun _ _ hg => ?_
  have hn := val_cellNE z i m L b p w
  rw [← hn]
  exact tabulate_models (fun j => cell_models U R m L b p w j ha hx hf hd hg)
    (fun _ _ _ => (MixedTail.cellB_size ..).trans hn.symm)

def tail : MixedCursor.Tail where
  advance := advance U R
  models := advance_models U R

theorem tail_out (m L b p w s j : E) {a A x X f F} (ha : BusOK z i a A)
    (hx : ColsOK z i x X) (hf : ColsOK z i f F) (t : Nat) :
    wireVal z i (((tail U R).advance m L b p w a x f s).out j) t =
      MixedTail.ports (val z i m) (val z i L) (val z i b) (val z i p) (val z i w)
        (val z i s) (val z i j) t := by
  have h := ((tail U R).models m L b p w ha hx hf s).out j t
  rw [MixedTail.advanceB_out] at h
  exact h

#print axioms cell_models
#print axioms advance_models
#print axioms tail
#print axioms tail_out

end CCV.ScaleCursor
