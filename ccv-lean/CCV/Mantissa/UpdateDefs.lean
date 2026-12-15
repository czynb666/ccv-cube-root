import CCV.Sharing.Div

namespace CCV.Mantissa
open Words Words.Bits Sharing Replay

def updateKBits (j : Nat) := (2*j).log2 + 1

def updateShift (B q : Nat) : Nat :=
  if 2^(B+1) ≤ q then 2 else if 2^B ≤ q then 1 else 0

def updateVal (B n a b k : Nat) : Nat × Nat :=
  let q := 2*n*a/b
  let r := updateShift B q
  (q / 2^r, k + r)

def updateWidth (B W : Nat) := B + W + 1

def updateQuot (B W : Nat) (n a b : Word) : Word :=
  let w := max B W
  let p := times (rounds (2*w)) w (Wire.low B n) (Wire.low W a)
  divide (updateWidth B W) (Wire.push 1 p) (Wire.low W b)

def updateMant (B : Nat) (q : Word) : Word :=
  Wire.choose (q (B+1)) (Wire.drop (B+2) 2 q)
    (Wire.choose (q B) (Wire.drop (B+2) 1 q) q)

/-- Low bit is suppressed when both tests fire. -/
def updateDelta (B : Nat) (q : Word) : Word :=
  Wire.low 2 (fun i => if i = 0 then .and (q B) (.not (q (B+1))) else q (B+1))

def updateExp (B j : Nat) (q k : Word) : Word :=
  add (rounds (updateKBits (j+1))) (Wire.low (updateKBits j) k) (updateDelta B q)

def updateWords (B W j : Nat) (n a b k : Word) : Word × Word :=
  let q := updateQuot B W n a b
  (updateMant B q, updateExp B j q k)

/-- Fixed shifts and extension alias existing addresses and one shared zero. -/
def updatePad (w z : Nat) (x : Bus) : Bus := fun i => if i < w then x i else z

def updateQuotB (B W z : Nat) (n a b : Bus) : Build Bus :=
  let w := max B W
  seqB (timesB (rounds (2*w)) w (updatePad B z n) (updatePad W z a)) fun p =>
  divideB (updateWidth B W) (fun i => if 1 ≤ i then p (i-1) else z) (updatePad W z b)

def updateQuotN (B W : Nat) :=
  timesN (rounds (2*max B W)) (max B W) + divideN (updateWidth B W)

def updateQuotD (B W : Nat) :=
  timesD (rounds (2*max B W)) + divideD (updateWidth B W)

def updateMantB (B : Nat) (q : Bus) : Build Bus :=
  seqB (chooseB B (q B) (fun i => q (1+i)) q) fun lo =>
  chooseB B (q (B+1)) (fun i => q (2+i)) lo

def updateMantN (B : Nat) := chooseN B + chooseN B
def updateMantD := chooseD + chooseD

def updateExpB (B j z : Nat) (q k : Bus) : Build Bus :=
  let L := updateKBits (j+1)
  seqB (activeB (q B) (q (B+1))) fun low =>
  addB (rounds L) L (updatePad (updateKBits j) z k)
    (updatePad 2 z (fun i => if i = 0 then low else q (B+1)))

def updateExpN (j : Nat) := slots 2 + addN (rounds (updateKBits (j+1))) (updateKBits (j+1))
def updateExpD (j : Nat) := 3 + addD (rounds (updateKBits (j+1)))

/-- The single division feeds both output lanes. -/
def updateB (B W j : Nat) (n a b k : Bus) : Build (Bus × Bus) :=
  seqB (treeLitB false) fun z =>
  seqB (updateQuotB B W z n a b) fun q =>
  seqB (updateMantB B q) fun m =>
  seqB (updateExpB B j z q k) fun e => pureB (m, e)

def updateN (B W j : Nat) := 1 + (updateQuotN B W + (updateMantN B + updateExpN j))
def updateD (B W j : Nat) := updateQuotD B W + max updateMantD (updateExpD j)

structure UpdateResult (D : Dag) (xs : List Bool) (p : Build (Bus × Bus))
    (B W j d : Nat) (value : Nat × Nat) : Prop where
  size : (compile D p).size = D.size + updateN B W j
  safe : Safe D.size (p D.size)
  gate : ∀ i, i < updateN B W j → (compile D p).gate (D.size+i) = (p D.size).gate i
  mant : DivBus (compile D p) B (d + updateD B W j) (p D.size).out.1
  exp : DivBus (compile D p) (updateKBits (j+1)) (d + updateD B W j) (p D.size).out.2
  mant_eq : busValue (compile D p) xs B (p D.size).out.1 = value.1
  exp_eq : busValue (compile D p) xs (updateKBits (j+1)) (p D.size).out.2 = value.2

end CCV.Mantissa
