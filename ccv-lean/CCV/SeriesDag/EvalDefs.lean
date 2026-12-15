import CCV.SeriesDag.MatrixDefs
import CCV.SeriesDag.TableDefs
import CCV.SeriesDag.Subst
import CCV.SeriesDag.Decode

namespace CCV.SeriesDag
open Sharing Series

/-- The builder inspects dimensions and gate addresses, never a semantic row or weight. -/
def evalB (B m : Nat) (p : Pins) : Mantissa.Engine := fun q =>
  seqB (geomB B m p q) fun S =>
  seqB (tableB B m p S) (substB B m)

def evalN (B m : Nat) := geomN B m + (tableN B m + substN B m)
def evalD (B m : Nat) := geomD B m + tableD B m + substD B m

def binaryB (B m : Nat) (desc : Bus) : Mantissa.Engine := fun q =>
  seqB (decodeB m desc) (fun p => evalB B m p q)

def binaryN (B m : Nat) := decodeN m + evalN B m
def binaryD (B m : Nat) := decodeD m + evalD B m

/-- Compact row records followed by one B-bit weight per row. -/
def tapeBits (B m : Nat) := layoutBits m + m*B

def tapeWeights (B m : Nat) : Mantissa.Lines := fun i j => layoutBits m + (i*B+j)

def readWeights (B m : Nat) (x : Env) : IVec := fun i =>
  (Words.val x B (fun j => .var (tapeWeights B m i j)) : Int)

def tapeB (B m : Nat) := binaryB B m id (tapeWeights B m)
def tapeDag (B m : Nat) := fromInputs (tapeBits B m) (tapeB B m)
def tapeOut (B m : Nat) := (tapeB B m (tapeBits B m)).out

end CCV.SeriesDag
