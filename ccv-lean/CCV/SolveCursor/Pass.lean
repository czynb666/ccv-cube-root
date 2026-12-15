import CCV.SolveCursor.Dimensions
import CCV.SolveCursor.Double
import CCV.SolveCursor.Form

namespace CCV.SolveCursor
open BuildCursor StageCursor MixedCursor MixedDag EngineCursor

variable (a : StageCursor.Alu) {z i : Nat}

/-- Each row reads the second matrix, the sum of powers, from the same doubling run. -/
def lin (W n : E) (g : Grid) (x : Wire) (u : Cols) : Plan Cols :=
  chain (double a W n g x (roundsE n)) fun s =>
  tabulate n (dotSize W n) fun j => a.zdot W n (s.2 j) u

theorem lin_models (W n : E) {g G x X u U}
    (hg : GridOK z i g G) (hx : BusOK z i x X) (hu : ColsOK z i u U) :
    Models z i (ColsOK z i) (lin a W n g x u) (linB (val z i W) (val z i n) G X U) := by
  unfold lin linB
  rw [← val_roundsE z i n, ← val_dotSize z i W n]
  refine (double_models a W n hg hx (roundsE n)).chain fun _ _ hs => ?_
  refine tabulate_models (fun j => a.zdot_models W n (hs.2 j) hu) ?_
  intro j _ b
  rw [SeriesDag.zdotB, Sharing.sDotWordB_size, val_dotSize]
  rfl

def pass (W m n : E) (p : Sys Wire) (x : Wire) (u : Cols) : Plan Cols :=
  chain (form a W m n p x u) fun g => lin a W n g x p.u

theorem pass_models (W m n : E) {p P x X u U}
    (hp : IntsOK z i p P) (hx : BusOK z i x X) (hu : ColsOK z i u U) :
    Models z i (ColsOK z i) (pass a W m n p x u)
      (passB (val z i W) (val z i m) (val z i n) P X U) := by
  unfold pass passB
  exact (form_models a W m n hp hx hu).chain fun _ _ hg => lin_models a W n hg hx hp.u

def passes : PassOps where
  run := pass a
  size := passSize
  val_size := val_passSize
  models := pass_models a

#print axioms lin_models
#print axioms pass_models
#print axioms passes

end CCV.SolveCursor
