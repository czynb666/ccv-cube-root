import CCV.Sharing.TreeDefs
import CCV.Words.Nearest

namespace CCV.Sharing
open Words Words.Bits

def ladderStepN (H t : Nat) :=
  timesN H t + (unitN t + (addN H t + timesN H t))
def ladderStepD (H : Nat) := unitD + addD H + timesD H

/-- The old power feeds both pins of the square and the adder. -/
def ladderStepB (H t j : Nat) (p g : Bus) : Build (Bus × Bus) :=
  seqB (timesB H t p p) fun sq =>
  seqB (unitB t j) fun u =>
  seqB (addB H t u p) fun sum =>
  seqB (timesB H t sum g) fun prod =>
  pureB (sq, prod)

def ladderN (H t k : Nat) := unitN t + k * ladderStepN H t
def ladderD (H k : Nat) := unitD + k * ladderStepD H

def ladderB (H t s : Nat) (z : Bus) : Nat → Build (Bus × Bus)
  | 0 => seqB (unitB t 0) fun u => pureB (z, u)
  | k+1 => seqB (ladderB H t s z k) fun a => ladderStepB H t (s * 2^k) a.1 a.2

def approxN (H t k : Nat) :=
  unitN t + (subN H t + (ladderN H t k + (timesN H t + dropN t)))
def approxD (H k : Nat) := unitD + subD H + ladderD H k + timesD H + dropD

def approxB (H t s k : Nat) (x y : Bus) : Build Bus :=
  seqB (unitB t s) fun u =>
  seqB (subB H t u y) fun z =>
  seqB (ladderB H t s z k) fun a =>
  seqB (timesB H t x a.2) fun prod =>
  dropB t (s * 2^k) prod

def incN (H t : Nat) := unitN t + addN H t
def incD (H : Nat) := unitD + addD H
def incB (H t : Nat) (q : Bus) : Build Bus :=
  seqB (unitB t 0) fun u => addB H t q u

def repairN (H t : Nat) := incN H t + (timesN H t + (uleN H t + chooseN t))
def repairD (H : Nat) := incD H + timesD H + uleD H + chooseD
def repairB (H t : Nat) (x y q : Bus) : Build Bus :=
  seqB (incB H t q) fun r =>
  seqB (timesB H t r y) fun prod =>
  seqB (uleB H t prod x) fun c =>
  chooseB t c r q

def fixedN (H t k : Nat) := approxN H t k + repairN H t
def fixedD (H k : Nat) := approxD H k + repairD H
def fixedB (H t s k : Nat) (x y : Bus) : Build Bus :=
  seqB (approxB H t s k x y) fun q => repairB H t x y q

def adjustN (H t : Nat) :=
  timesN H t + (subN H t + (addN H t + (uleN H t + (incN H t + chooseN t))))
def adjustD (H : Nat) := max (timesD H + subD H + addD H + uleD H) (incD H) + chooseD
def adjustB (H t : Nat) (x y q : Bus) : Build Bus :=
  seqB (timesB H t q y) fun prod =>
  seqB (subB H t x prod) fun r =>
  seqB (addB H t r r) fun twice =>
  seqB (uleB H t y twice) fun c =>
  seqB (incB H t q) fun up =>
  chooseB t c up q

/-- Internal tests and leaf buses are addresses, not builders. -/
def divPickB (t : Nat) (test : Bus) (f : Nat → Bus) : Nat → Nat → Build Bus
  | 0, lo => pureB (f lo)
  | k+1, lo =>
    seqB (divPickB t test f k (lo + 2^k)) fun hi =>
    seqB (divPickB t test f k lo) fun bot =>
    chooseB t (test (lo + 2^k)) hi bot

def divPickN (t k : Nat) := (2^k-1) * chooseN t
def divPickD (k : Nat) := k * chooseD

def activeB (l r : Nat) : Build Nat :=
  patch 2 (.and (.var 0) (.not (.var 1))) (fun i => if i = 0 then l else r)

def divLeadN (H t W : Nat) := W * unitN t + (W * uleN H t + zeroN 1)
def divLeadD (H : Nat) := max (unitD + uleD H) zeroD

/-- Generate each one-hot word once for the threshold and dummy divisor. -/
def divLeadB (H t W : Nat) (y : Bus) : Build ((Nat → Bus) × Bus × Nat) :=
  seqB (parB W (unitN t) (unitB t)) fun units =>
  seqB (parB W (uleN H t) (fun j => uleB H t (units j) y)) fun tests =>
  seqB (zeroB 1) fun z =>
  pureB (units, (fun j => if j < W then tests j else z 0), z 0)

def divBranchN (H t k : Nat) := slots 2 + (chooseN t + fixedN H t k)
def divBranchD (H k : Nat) := 3 + chooseD + fixedD H k
def divBranchB (H t k : Nat) (x y : Bus) (units : Nat → Bus) (test : Bus) (j : Nat) : Build Bus :=
  seqB (activeB (test j) (test (j+1))) fun c =>
  seqB (chooseB t c y (units j)) fun u =>
  fixedB H t (j+1) k x u

def quotientN (W : Nat) :=
  let H := height W
  let t := divBits W
  let k := rounds W
  divLeadN H t W + (W * divBranchN H t k + divPickN t k)
def quotientD (W : Nat) :=
  divLeadD (height W) + divBranchD (height W) (rounds W) + divPickD (rounds W)

def quotientB (W : Nat) (x y : Bus) : Build Bus :=
  let H := height W
  let t := divBits W
  let k := rounds W
  seqB (divLeadB H t W y) fun a =>
  seqB (parB W (divBranchN H t k) (divBranchB H t k x y a.1 a.2.1)) fun branches =>
  divPickB t a.2.1 (fun j => if j < W then branches j else fun _ => a.2.2) k 0

def divideN (W : Nat) := lowN (divBits W) + (lowN (divBits W) + quotientN W)
def divideD (W : Nat) := lowD + quotientD W

/-- Keep both padded operands available for remainder and rounding. -/
def divRunB (W : Nat) (x y : Bus) : Build (Bus × Bus × Bus) :=
  seqB (lowB (divBits W) W x) fun a =>
  seqB (lowB (divBits W) W y) fun b =>
  seqB (quotientB W a b) fun q => pureB (a, b, q)

def divideB (W : Nat) (x y : Bus) : Build Bus :=
  seqB (divRunB W x y) fun a => pureB a.2.2

def nearestN (W : Nat) := divideN W + adjustN (height W) (divBits W)
def nearestD (W : Nat) := divideD W + adjustD (height W)
def nearestB (W : Nat) (x y : Bus) : Build Bus :=
  seqB (divRunB W x y) fun a => adjustB (height W) (divBits W) a.1 a.2.1 a.2.2

end CCV.Sharing
