import CCV.MixedBridge.Width
import CCV.MixedTensor.Tensor

namespace CCV.MixedCoefficients
open CCV.MixedSeries CCV.MixedBridge CCV.Spin

def fzero : Fraction := ⟨0, 1⟩
def fone : Fraction := ⟨1, 1⟩
def fnat (n : Nat) : Fraction := ⟨n, 1⟩
def fneg (a : Fraction) : Fraction := ⟨-a.num, a.den⟩
def fadd (a b : Fraction) : Fraction :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den⟩
def fsub (a b : Fraction) := fadd a (fneg b)
def fmul (a b : Fraction) : Fraction := ⟨a.num * b.num, a.den * b.den⟩

/-- The zero branch agrees with total reciprocal in `Rat`. -/
def finv (a : Fraction) : Fraction :=
  if a.num = 0 then fzero
  else ⟨if a.num < 0 then -(a.den : Int) else (a.den : Int), a.num.natAbs⟩

def fdiv (a b : Fraction) := fmul a (finv b)

variable {n k : Nat}

def fsumOn (f : Fin n → Fraction) : List (Fin n) → Fraction
  | [] => fzero
  | i :: is => fadd (f i) (fsumOn f is)

def fsum (f : Fin n → Fraction) := fsumOn f (List.finRange n)

def frs : Nat → (Nat → Fraction) → Fraction
  | 0, _ => fzero
  | t+1, f => fadd (frs t f) (f t)

structure Good (b : Nat) (v : Fraction) (x : Rat) : Prop where
  rep : Represents v x
  small : ShortEntry b v

structure FMat (n : Nat) where
  a : Fraction
  z : Fin n → Fraction

structure MGood (b : Nat) (v : FMat n) (x : Mat n) : Prop where
  a : Good b v.a x.a
  z : ∀ i, Good b (v.z i) (x.z i)

def mscalar (s : Fraction) : FMat n := ⟨s, fun _ => fzero⟩
def madd (a b : FMat n) : FMat n := ⟨fadd a.a b.a, fun i => fadd (a.z i) (b.z i)⟩
def msub (a b : FMat n) : FMat n := ⟨fsub a.a b.a, fun i => fsub (a.z i) (b.z i)⟩
def mscl (s : Fraction) (a : FMat n) : FMat n := ⟨fmul s a.a, fun i => fmul s (a.z i)⟩
def mhat (a : FMat n) : FMat n := ⟨a.a, fun i => fneg (a.z i)⟩
def mcoord (v : FMat (k+1)) : Nat → Fraction
  | 0 => v.a
  | c+1 => if h : c < k then v.z (Fin.castSucc (⟨c,h⟩ : Fin k)) else fzero

def fdot (x y : Fin n → Fraction) :=
  fmul (fdiv (fnat n) (fsub (fnat n) fone)) (fsum fun i => fmul (x i) (y i))
def mdet (x : FMat n) := fsub (fmul x.a x.a) (fdot x.z x.z)
def minv (x : FMat n) := mscl (finv (mdet x)) (mhat x)

def dotBits (n b c : Nat) := (n + (n + 0 + 1)) + (b + c + 1)*n
def detBits (n b : Nat) := b + b + dotBits n b b + 1
def invBits (n b : Nat) := detBits n b + b

end CCV.MixedCoefficients
