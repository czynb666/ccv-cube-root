import Init

namespace CCV.Defect

/-- Symmetric relative error, used on positive rational values. -/
def E (e x y : Rat) : Prop := (1 - e) * x ≤ y ∧ (1 - e) * y ≤ x

def Near (e x y : Rat) : Prop := x ≤ y + e ∧ y ≤ x + e

def mix (p x y : Rat) : Rat := p * x + (1 - p) * y

def theta (p a b : Rat) : Rat := p * a / mix p a b

def tau (B : Nat) : Rat := 1 / (2 : Rat) ^ B

end CCV.Defect
