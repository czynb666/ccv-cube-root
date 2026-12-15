import CCV.MixedCoefficients.Rows

namespace CCV.MixedInvRoute
open MixedCoefficients MixedSeries

/-- A first factor and, for a quadratic coefficient, an ordered second factor. -/
inductive Col where
  | A (r : Nat)
  | Q (r l : Nat)

def Col.first : Col → Nat
  | .A r | .Q r _ => r

def Col.parent (q : Col) (P k : Nat) := q.first % (P*(k+1)) / (k+1)

def Col.read (q : Col) (f : FSlice) : Fraction :=
  match q with
  | .A r => f.A r
  | .Q r l => f.Q r l

/-- Fixed-point coordinates of the identity, in the original tape width. -/
def unitWords (k p : Nat) : WordsIn k := (((2^p : Nat) : Int), fun _ => 0)

end CCV.MixedInvRoute
