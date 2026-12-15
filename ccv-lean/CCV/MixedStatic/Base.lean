import CCV.MixedCoefficients.Rows

namespace CCV.MixedStatic
open MixedCoefficients MixedSeries Slots.Mix

variable {k : Nat}

/-- Retain the row number even when the dynamic inverse slot is left empty. -/
def stripInv : Option (Node (k+1)) → Option (Node (k+1))
  | some (.un .inv _) => none
  | q => q

/-- The old array is unreachable after removing inverse rows. -/
def staticRow (j P t i c : Nat) (q : Option (Node (k+1))) : FSlice :=
  row j (fun _ => mscalar fzero) P t i c (stripInv q)

inductive Field where
  | u
  | A (r : Nat)
  | Q (r s : Nat)

def Field.pick : Field → FSlice → Fraction
  | .u, x => x.u
  | .A r, x => x.A r
  | .Q r s, x => x.Q r s

/-- A scalar basis column needs no free coordinate; its first probe is a dummy. -/
def Field.probe (k : Nat) : Field → Fin (k+1)
  | .A r => ⟨r % (k+1) - 1, Nat.lt_of_le_of_lt (Nat.sub_le ..) (Nat.mod_lt _ (Nat.succ_pos k))⟩
  | _ => Fin.last k

/-- Two's-complement numerator or unsigned denominator, low bit first. -/
def digit (B : Nat) (x : Fraction) (den : Bool) (l : Nat) : Bool :=
  if den then (BitVec.ofNat (B+2) x.den).getLsbD l
  else (BitVec.ofInt (B+2) x.num).getLsbD l

end CCV.MixedStatic
