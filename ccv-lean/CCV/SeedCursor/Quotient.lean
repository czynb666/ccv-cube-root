import CCV.TreeCursor.TwigBit

namespace CCV.SeedCursor
open IndexExpr Registers

/-- Keep an unreduced signed numerator until the requested digit is known. -/
structure Q (v : Nat) where
  pos : Expr v
  neg : Expr v
  den : Expr v

namespace Q
variable {v : Nat}

def eval (z : Nat) (x : Bank v) (e : Q v) : Rat :=
  ((e.pos.eval z x : Rat) - (e.neg.eval z x : Rat)) / (e.den.eval z x : Rat)

def Valid (z : Nat) (x : Bank v) (e : Q v) : Prop := 0 < e.den.eval z x

def ofNat (a : Expr v) : Q v := ⟨a, 0, 1⟩
def zero : Q v := ofNat 0
def one : Q v := ofNat 1
def minus (a : Q v) : Q v := ⟨a.neg, a.pos, a.den⟩
def add (a b : Q v) : Q v :=
  ⟨a.pos*b.den + b.pos*a.den, a.neg*b.den + b.neg*a.den, a.den*b.den⟩
def sub (a b : Q v) : Q v := a.add b.minus
def mul (a b : Q v) : Q v :=
  ⟨a.pos*b.pos + a.neg*b.neg, a.neg*b.pos + a.pos*b.neg, a.den*b.den⟩
def iteLt (i j : Expr v) (a b : Q v) : Q v :=
  ⟨.iteLt i j a.pos b.pos, .iteLt i j a.neg b.neg, .iteLt i j a.den b.den⟩
def inv (a : Q v) : Q v :=
  iteLt a.neg a.pos ⟨a.den, 0, a.pos-a.neg⟩
    (iteLt a.pos a.neg ⟨0, a.den, a.neg-a.pos⟩ zero)

end Q
end CCV.SeedCursor
