import CCV.MixedDag.Base

namespace CCV.MixedDag
open Sharing Series SeriesDag MixedSeries

/-- The two tests only depend on the shape. On a tie the second leg is zero. -/
def coeffB (W m : Nat) (p : System Bus) (z : Bus) (i j k : Nat) : Build Bus :=
  addB (rounds W) W (if level m k ≤ level m j then p.Q i j k else z)
    (if level m k < level m j then p.Q i k j else z)

def formCellB (W m n : Nat) (p : System Bus) (z : Bus) (a : Lines) (i j : Nat) : Build Bus :=
  seqB (parB n (addN (rounds W) W) (coeffB W m p z i j)) fun c =>
  seqB (zdotB W n c a) fun t =>
  addB (rounds W) W (p.A i j) t

def formCellN (W n : Nat) := n * addN (rounds W) W + (zdotN W n + addN (rounds W) W)
def formB (W m n : Nat) (p : System Bus) (z : Bus) (a : Lines) : Build Matrix :=
  parB n (n * formCellN W n) (fun i => parB n (formCellN W n) (formCellB W m n p z a i))

def formN (W n : Nat) := n * (n * formCellN W n)
def formD (W n : Nat) := addD (rounds W) + zdotD W n + addD (rounds W)

/-- One literal for the diagonal; all off-diagonal entries share the zero bus. -/
def doubleB (W n : Nat) (A : Matrix) (z : Bus) : Nat → Build (Matrix × Matrix)
  | 0 => seqB (zlitB W (radix 0)) fun e => pureB (A, fun i j => if i = j then e else z)
  | r+1 => seqB (doubleB W n A z r) (dblStepB W n 0)

def doubleN (W n r : Nat) := W + r * dblN W n
def doubleD (W n r : Nat) := r * dblD W n

def linB (W n : Nat) (A : Matrix) (z : Bus) (u : Lines) : Build Lines :=
  seqB (doubleB W n A z (rounds n)) fun U =>
  parB n (zdotN W n) (fun i => zdotB W n (U.2 i) u)

def linN (W n : Nat) := doubleN W n (rounds n) + n * zdotN W n
def linD (W n : Nat) := doubleD W n (rounds n) + zdotD W n

def passB (W m n : Nat) (p : System Bus) (z : Bus) (a : Lines) : Build Lines :=
  seqB (formB W m n p z a) fun A => linB W n A z p.u

def passN (W n : Nat) := formN W n + linN W n
def passD (W n : Nat) := formD W n + linD W n

def loopB (W m n : Nat) (p : System Bus) (z : Bus) : Nat → Build Lines
  | 0 => pureB (fun _ => z)
  | r+1 =>
    seqB (loopB W m n p z r) fun a =>
    seqB (passB W m n p z a) fun y =>
    pureB (fun i => if level m i < 2^(r+1) then y i else z)

def solveB (m n H : Nat) (p : System Bus) : Build Lines :=
  let W := workWidth n H
  seqB (zlitB W 0) fun z => loopB W m n p z (rounds (n+1))

def solveN (n H : Nat) := workWidth n H + rounds (n+1) * passN (workWidth n H) n
def solveD (n H : Nat) := rounds (n+1) * passD (workWidth n H) n

end CCV.MixedDag
