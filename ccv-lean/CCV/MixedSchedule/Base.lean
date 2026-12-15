import CCV.Capacity.Choose
import CCV.Congruence.Storage
import CCV.MixedInput.Bridge

namespace CCV.MixedSchedule

open Spin

def pad (P : Nat) := max 1 (17*P)
def stages (P : Nat) := 4096 * Capacity.blocks P
def coords (P N : Nat) := pad P * N
def ell (P N : Nat) := Series.rounds (coords P N + N + stages P + 8)
def bits (P N : Nat) := 8 * (stages P + ell P N + 4)
def degree (P N : Nat) := 2^(Series.rounds (bits P N)) - 1
def grid (P N : Nat) := 2^(bits P N)
def width (P N : Nat) := bits P N + (stages P + 4) + 2
def variables (P N : Nat) := degree P N * coords P N

variable {a : Nat}

/-- Scalar first, then the independent vector entries. -/
def component (u : Coordinates.Data a) : Fin (a+1) → Rat := Fin.cases u.1 u.2

abbrev Cell (P N : Nat) := Fin N → BitVec (width P N)
abbrev Bank (P N : Nat) := Fin (pad P) → Cell P N

def packCell (P : Nat) (u : Coordinates.Data a) : Cell P (a+1) :=
  fun c => BitVec.ofInt (width P (a+1)) (Series.encode (bits P (a+1)) (component u c))

def loadCell {P : Nat} (v : Cell P (a+1)) : Coordinates.Data a :=
  (Series.decode (bits P (a+1)) (v 0).toInt,
    fun i => Series.decode (bits P (a+1)) (v i.succ).toInt)

def rounded (P : Nat) (v : Option (Coordinates.Data a)) : Coordinates.Data a :=
  Coordinates.encode (Grid.rounded (grid P (a+1))
    (Coordinates.decode (v.getD (Coordinates.encode (scalar 0)))))

end CCV.MixedSchedule
