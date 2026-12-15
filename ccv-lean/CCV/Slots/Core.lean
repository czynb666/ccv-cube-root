import CCV.Spin.Convolution
import CCV.Spin.ActionJordan

namespace CCV.Slots

open CCV.Ball CCV.Spin

variable {n : Nat} {V : Type} [Space V]

/-- Ordered coefficient of a product, tested against arbitrary vectors.
    A product of two spin matrices need not itself be a spin matrix. -/
def mulTest (R : Rep n V) (C F : Nat → Mat n) (k : Nat) (t u : V) : Rat :=
  total (k+1) (fun j => ip t (R.op (C (k-j)) (R.op (F j) u)))

def constCoeff (A : Mat n) (k : Nat) : Mat n := if k = 0 then A else scalar 0

def posCoeff (r : Rat) (k : Nat) : Mat n := scalar (if k ≤ 1 then r else 0)

def negCoeff (r : Rat) (k : Nat) : Mat n := scalar (r⁻¹ * (-1)^k)

end CCV.Slots
