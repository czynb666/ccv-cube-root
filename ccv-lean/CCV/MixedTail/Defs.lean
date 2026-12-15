import CCV.MixedClear.Product
import CCV.MixedSeries.Backscale

namespace CCV.MixedTail
open Sharing SeriesDag MixedSeries MixedDag MixedClear
open Series (rounds)

/-- One bound for the dyadic shift and all copies of the variable denominator. -/
def scaleBits (m L b p : Nat) := p + 3*L + width (L*m) b * (2*(L*m))

def temp (m L b p w : Nat) := scaleBits m L b p + w + width (L*m) b + L + 2
def outWidth (m L b p w : Nat) := 2*temp m L b p w + 1

def scaleB (m L b p w : Nat) (a : Bus) (q k : Nat) : Build Bus :=
  let W := temp m L b p w
  seqB (prodB W (rounds (2*(L*m))) (width (L*m) b) k (fun _ => a)) (pushB W q)

def scaleN (m L b p w : Nat) :=
  let W := temp m L b p w
  prodN W (rounds (2*(L*m))) + pushN W

def scaleD (m L b p w : Nat) := prodD (temp m L b p w) (rounds (2*(L*m))) + pushD

/-- The last coefficient multiplies the old constant, not a series entry. -/
def coeff (m L d p j t : Nat) :=
  if t < L then multiplier m L d (2^p) j t else base m L d

def coeffB (m L b p w : Nat) (a : Bus) (j t : Nat) : Build Bus :=
  if t < L then scaleB m L b p w a (p+3*(L-(t+1))) (2*(L*m)-weight m (t*m+j))
  else scaleB m L b p w a (3*L) (2*(L*m))

def denomB (m L b p w : Nat) (a : Bus) : Build Bus :=
  scaleB m L b p w a (p+3*L) (2*(L*m))

def inputs (m L b w : Nat) (z old : Lines) (lo j t : Nat) : Bus :=
  if t < L then signWire (width (L*m) b) lo (z (t*m+j)) else signWire w lo (old j)

def dotB (m L b p w : Nat) (z old : Lines) (lo j : Nat) (c : Lines) : Build Bus :=
  zdotB (temp m L b p w) (L+1) (inputs m L b w z old lo j) c

def cellB (m L b p w : Nat) (a : Bus) (z old : Lines) (den g : Bus) (j : Nat) : Build Bus :=
  let W := temp m L b p w
  seqB (parB (L+1) (scaleN m L b p w) (coeffB m L b p w a j)) fun c =>
  seqB (dotB m L b p w z old (g (p+1)) j c) fun num =>
  gridTwosB W num den g

def cellN (m L b p w : Nat) :=
  let W := temp m L b p w
  (L+1)*scaleN m L b p w + (zdotN W (L+1) + gridTwosN W)

def cellD (m L b p w : Nat) :=
  let W := temp m L b p w
  scaleD m L b p w + (zdotD W (L+1) + gridTwosD W)

/-- Share the denominator and the one-hot grid between all output lanes. -/
def advanceB (m L b p w : Nat) (a : Bus) (z old : Lines) : Build Lines :=
  seqB (denomB m L b p w a) fun den =>
  seqB (unitB (temp m L b p w) p) fun g =>
  parB m (cellN m L b p w) (cellB m L b p w a z old den g)

def advanceN (m L b p w : Nat) :=
  scaleN m L b p w + (unitN (temp m L b p w) + m*cellN m L b p w)

def advanceD (m L b p w : Nat) := scaleD m L b p w + (unitD + cellD m L b p w)

end CCV.MixedTail
