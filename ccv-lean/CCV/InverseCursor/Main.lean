import CCV.InverseCursor.Dot
import CCV.InverseCursor.Grid
import CCV.InverseCursor.Matrix
import CCV.InverseCursor.Layout

namespace CCV.InverseCursor
open BuildCursor MixedCursor

set_option autoImplicit false

variable (a : StageCursor.Alu) (f : Fractions) (L : Lookup) {z i : Nat}

/-- A flat position determines the order, padded row and coordinate. -/
def decoded (m P k : E) (p : Panel) (x : Wire) (t : E) (q : Column) : Plan Fraction :=
  let n := k+1
  let w := capacity P * n
  route a f (matrices f (dots f)) (grids a f) L m P k (t/w) (t%w/n) (t%w%n) q p x

theorem decoded_models (m P k t : E) (q : Column) {p Q x X} (hn : 3 ≤ val z i k+1)
    (hp : PanelOK z i p Q) (hx : BusOK z i x X) :
    Models z i (FractionOK z i) (decoded a f L m P k p x t q)
      (MixedInvRoute.flatB (val z i m) (val z i P) (val z i k) id Q X (val z i t) (q.eval z i)) := by
  let n := k+1
  let w := capacity P * n
  unfold MixedInvRoute.flatB
  rw [← val_capacity z i P]
  exact route_models a f (matrices f (dots f)) (grids a f) L m P k (t/w) (t%w/n) (t%w%n) q hn hp hx

/-- Retain the composed emitter. Use the column-independent length and
    output pair so a surrounding parallel batch can index them directly. -/
def flatPlan (m P k : E) (p : Panel) (x : Wire) (t : E) (q : Column) : Plan Fraction := fun b =>
  ⟨routeSize m P k, routePorts m P k b, (decoded a f L m P k p x t q b).emit⟩

theorem flat_models (m P k t : E) (q : Column) {p Q x X} (hn : 3 ≤ val z i k+1)
    (hp : PanelOK z i p Q) (hx : BusOK z i x X) :
    Models z i (FractionOK z i) (flatPlan a f L m P k p x t q)
      (MixedInvRoute.flatB (val z i m) (val z i P) (val z i k) id Q X (val z i t) (q.eval z i)) := by
  intro b
  refine ⟨?_, ?_, (decoded_models a f L m P k t q hn hp hx b).gate⟩
  · rw [MixedInvRoute.flat_size]
    exact val_routeSize z i m P k
  · rw [MixedInvRoute.flat_out]
    exact routePorts_ok z i m P k b

def inverse : MixedCursor.Inverse where
  flat := flatPlan a f L
  models := flat_models a f L

#check (inverse : StageCursor.Alu → MixedCursor.Fractions → MixedCursor.Lookup → MixedCursor.Inverse)
#print axioms decoded_models
#print axioms flat_models
#print axioms inverse

end CCV.InverseCursor
