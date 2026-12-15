import CCV.MixedStatic.Queries

namespace CCV.MixedDigits
open MixedCoefficients MixedSeries

/-- The only parameter-dependent leaves are the dimension and a pair of product trees. -/
inductive Term (n : Nat) where
  | zero | one | dim | scale
  | neg (x : Term n)
  | inv (x : Term n)
  | add (x y : Term n)
  | mul (x y : Term n)
  | sum (f : Fin n → Term n)

namespace Term
variable {n : Nat}

def eval (j : Nat) : Term n → Fraction
  | .zero => fzero
  | .one => fone
  | .dim => fnat n
  | .scale => fscale j
  | .neg x => fneg (x.eval j)
  | .inv x => finv (x.eval j)
  | .add x y => fadd (x.eval j) (y.eval j)
  | .mul x y => fmul (x.eval j) (y.eval j)
  | .sum f => fsum fun i => (f i).eval j

/-- Height counts arithmetic nodes, not the gates inside an arithmetic node. -/
inductive Valid (j : Nat) : Nat → Term n → Prop where
  | zero {h} : Valid j h .zero
  | one {h} : Valid j h .one
  | dim {h} : Valid j h .dim
  | scale {h} : Valid j h .scale
  | neg {h x} : Valid j h x → Valid j (h+1) (.neg x)
  | inv {h x} : Valid j h x → 0 < (x.eval j).num → Valid j (h+1) (.inv x)
  | add {h x y} : Valid j h x → Valid j h y → Valid j (h+1) (.add x y)
  | mul {h x y} : Valid j h x → Valid j h y → Valid j (h+1) (.mul x y)
  | sum {h} {f : Fin n → Term n} : (∀ i, Valid j h (f i)) → Valid j (h+1) (.sum f)

def sub (x y : Term n) := add x (neg y)
def div (x y : Term n) := mul x (inv y)
def two : Term n := add one one
def half : Term n := div one two
def sigma : Term n := div dim (mul two (sub dim one))
def normal (a i : Fin n) : Term n := sub (if i = a then one else zero) (div one dim)
def dot (x y : Fin n → Term n) : Term n :=
  mul (div dim (sub dim one)) (sum fun i => mul (x i) (y i))

end Term
end CCV.MixedDigits
