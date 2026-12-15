import CCV.SeriesDag.Laws

namespace CCV.SeriesDag
open Sharing Series

/-- If both masks are set then this entry receives both weights, hence the full unit. -/
def imatPickB (W : Nat) (p : Pins) (i j : Nat) (zero unit neg x y : Bus) : Build Bus :=
  seqB (chooseB W (p.inv i j) neg zero) fun other =>
  seqB (chooseB W (p.lhs i j) unit y) fun withRight =>
  seqB (chooseB W (p.lhs i j) x other) fun noRight =>
  chooseB W (p.rhs i j) withRight noRight

def imatPickN (W : Nat) := chooseN W + (chooseN W + (chooseN W + chooseN W))
def imatPickD := chooseD + chooseD + chooseD

/-- The weight and its complement are prepared just once for each row. -/
def imatRowB (W B m : Nat) (p : Pins) (q : Mantissa.Lines) (zero unit neg : Bus)
    (i : Nat) : Build (Nat → Bus) :=
  seqB (lowB W B (q i)) fun x =>
  seqB (subB (rounds W) W unit x) fun y =>
  parB m (imatPickN W) (fun j => imatPickB W p i j zero unit neg x y)

def imatRowN (W m : Nat) := lowN W + (subN (rounds W) W + m * imatPickN W)
def imatD (W : Nat) := lowD + subD (rounds W) + imatPickD

/-- The second output is the scaled identity, wired to the same literal buses. -/
def imatB (B m : Nat) (p : Pins) (q : Mantissa.Lines) : Build (Matrix × Matrix) :=
  let W := width B m
  seqB (zlitB W 0) fun zero =>
  seqB (zlitB W (radix B)) fun unit =>
  seqB (zlitB W (-radix B)) fun neg =>
  seqB (parB m (imatRowN W m) (imatRowB W B m p q zero unit neg)) fun A =>
  pureB (A, fun i j => if i = j then unit else zero)

def imatN (W m : Nat) := W + (W + (W + m * imatRowN W m))

/-- Both products read the old power; the sum is aligned at a static shift. -/
def dblCellB (W m k : Nat) (P S : Matrix) (i j : Nat) : Build (Bus × Bus) :=
  seqB (zdotB W m (P i) (fun l => P l j)) fun pp =>
  seqB (zdotB W m (P i) (fun l => S l j)) fun ps =>
  seqB (pushB W k (S i j)) fun t =>
  seqB (addB (rounds W) W t ps) fun u =>
  pureB (pp, u)

def dblCellN (W m : Nat) :=
  zdotN W m + (zdotN W m + (pushN W + addN (rounds W) W))

def dblStepB (W m k : Nat) (U : Matrix × Matrix) : Build (Matrix × Matrix) :=
  let n := dblCellN W m
  seqB (parB m (m*n) (fun i => parB m n (dblCellB W m k U.1 U.2 i))) fun a =>
  pureB (fun i j => (a i j).1, fun i j => (a i j).2)

def dblN (W m : Nat) := m * (m * dblCellN W m)
def dblD (W m : Nat) := zdotD W m + pushD + addD (rounds W)

def idblB (B m : Nat) (p : Pins) (q : Mantissa.Lines) : Nat → Build (Matrix × Matrix)
  | 0 => imatB B m p q
  | r+1 => seqB (idblB B m p q r) (dblStepB (width B m) m (2^r*B))

def geomB (B m : Nat) (p : Pins) (q : Mantissa.Lines) : Build Matrix :=
  seqB (idblB B m p q (rounds m)) fun U => pureB U.2

def geomN (B m : Nat) := imatN (width B m) m + rounds m * dblN (width B m) m
def geomD (B m : Nat) := imatD (width B m) + rounds m * dblD (width B m) m

end CCV.SeriesDag
