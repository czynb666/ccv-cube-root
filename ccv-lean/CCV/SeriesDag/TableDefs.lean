import CCV.SeriesDag.Laws
import CCV.SeriesDag.TableFacts

namespace CCV.SeriesDag
open Sharing Series

namespace Table

/-- Every candidate has the same stride, also at order zero. -/
def maskedB (B m n i : Nat) (p : Pins) (C : Matrix) (z : Bus) (a : Nat) : Build Bus :=
  let W := width B m
  seqB (zdotB W B (fun l => if l < n then C a (l+1) else z) (fun l => C i (n-l)))
    fun u => chooseB W (p.inv i a) u z

def maskedN (W B : Nat) := zdotN W B + chooseN W
def maskedD (W B : Nat) := zdotD W B + chooseD

/-- Negate only the selected sum, not the individual unselected convolutions. -/
def invB (B m n i : Nat) (p : Pins) (C : Matrix) (z : Bus) : Build Bus :=
  let W := width B m
  seqB (parB m (maskedN W B) (maskedB B m n i p C z)) fun u =>
  seqB (zsumB W m u) (subB (rounds W) W z)

def invN (W B m : Nat) := m * maskedN W B + (zsumN W m + subN (rounds W) W)
def invD (W B m : Nat) := maskedD W B + zsumD W m + subD (rounds W)

def rowB (B m n : Nat) (p : Pins) (C : Matrix) (z pos neg : Bus) (i : Nat) : Build Bus :=
  let W := width B m
  seqB (invB B m n i p C z) fun u =>
  seqB (chooseB W (p.minus i) neg u) (chooseB W (p.plus i) pos)

def rowN (W B m : Nat) := invN W B m + (chooseN W + chooseN W)
def rowD (W B m : Nat) := invD W B m + chooseD + chooseD

/-- Both source literals and zero are shared by every row of this order. -/
def rhsB (B m n : Nat) (p : Pins) (C : Matrix) : Build (Nat → Bus) :=
  let W := width B m
  seqB (zlitB W 0) fun z =>
  seqB (zlitB W (plusVal B m n)) fun pos =>
  seqB (zlitB W (minusVal B m n)) fun neg =>
  parB m (rowN W B m) (rowB B m n p C z pos neg)

def rhsN (W B m : Nat) := W + (W + (W + m * rowN W B m))

/-- The right-hand side is built once; the rescaling and old columns are aliases. -/
def stepB (B m n : Nat) (p : Pins) (S C : Matrix) : Build Matrix :=
  let W := width B m
  seqB (rhsB B m n p C) fun r =>
  seqB (parB m (zdotN W m) (fun i => zdotB W m (S i) r)) fun y =>
  pureB (fun i k => if k = n+1 then zshr W (2^rounds m*B) (y i) else C i k)

def stepN (B m : Nat) :=
  let W := width B m
  rhsN W B m + m * zdotN W m

def stepD (B m : Nat) :=
  let W := width B m
  rowD W B m + zdotD W m

def fillB (B m : Nat) (p : Pins) (S : Matrix) : Nat → Build Matrix
  | 0 => seqB (zlitB (width B m) 1) fun one => pureB (fun _ _ => one)
  | n+1 => seqB (fillB B m p S n) (stepB B m n p S)

end Table

def tableB (B m : Nat) (p : Pins) (S : Matrix) := Table.fillB B m p S B
def tableN (B m : Nat) := width B m + B * Table.stepN B m
def tableD (B m : Nat) := B * Table.stepD B m

end CCV.SeriesDag
