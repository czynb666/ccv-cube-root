import CCV.Model.Core

namespace CCV.NoFanout

open CCV.Model

variable {N : Nat}

/-- Distance on corresponding slots. Empty slots do not contribute. In the
    network theorems the two runs have identical kinds at every slot. -/
def cellDist : Option (Val N) → Option (Val N) → Nat
  | some (.bit a), some (.bit b) => Plane.bitDist a b
  | some (.plane u), some (.plane v) => Plane.dist u v
  | some _, some _ => 2
  | _, _ => 0

def outDist (z w : Option (Val N) × Option (Val N)) : Nat :=
  cellDist z.1 w.1 + cellDist z.2 w.2

def refDist (v w : Nat → Option (Val N)) (g : Gate N) : Nat :=
  (g.refs.map fun p => cellDist (v p) (w p)).sum

/-- Different external data are charged once per load occurrence. -/
def charge (x y : Nat → Bool) : Gate N → Nat
  | .input i => Plane.bitDist (x i) (y i)
  | _ => 0

end CCV.NoFanout
