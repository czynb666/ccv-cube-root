import CCV.MixedSeries.System

namespace CCV.MixedSeries
open Series

/-- The second leg has no higher order than the first. On ties retain
    each ordered monomial exactly once, even on the diagonal. -/
def directed (m : Nat) (F : System Int) (i j k : Nat) : Int :=
  (if level m k ≤ level m j then F.Q i j k else 0) +
    (if level m k < level m j then F.Q i k j else 0)

def matrix (m n : Nat) (F : System Int) (x : IVec) : IMat := fun i j =>
  F.A i j + isum n (fun k => directed m F i j k * x k)

def product (n : Nat) (A : IMat) (u : IVec) : IVec := fun i => isum n fun j => A i j * u j

def solveLinear (n : Nat) (A : IMat) (u : IVec) : IVec :=
  product n (idbl 0 n A (rounds n)).2 u

def step (m n : Nat) (F : System Int) (x : IVec) := solveLinear n (matrix m n F x) F.u

/-- Erase the high tail before it can feed another matrix formation. -/
def iterate (m n : Nat) (F : System Int) : Nat → IVec
  | 0 => fun _ => 0
  | r+1 =>
    let y := step m n F (iterate m n F r)
    fun i => if level m i < 2^(r+1) then y i else 0

def solve (m n : Nat) (F : System Int) := iterate m n F (rounds (n+1))

end CCV.MixedSeries
