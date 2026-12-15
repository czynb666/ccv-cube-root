import Init

namespace CCV.Variance

/-- Exactly the ranks 1 through k. -/
def sum1 (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => sum1 f k + f (k+1)

def r (H : Nat → Nat) (i : Nat) := H i - H (i-1)
def rise (H J : Nat → Nat) (i : Nat) := J i - H i
def sq (H : Nat → Nat) (k : Nat) := sum1 (fun i => r H i ^ 2) k
def cost (H J g : Nat → Nat) (p k : Nat) := sum1 (fun i => rise H J i * g i ^ p) k

structure History (H : Nat → Nat) : Prop where
  zero : H 0 = 0
  mono : ∀ i, H i ≤ H (i+1)
  finite : ∃ b, ∀ i, H i ≤ b

/-- Only ranks where the record increases need the two contact inequalities. -/
structure Contact (H J g : Nat → Nat) : Prop where
  grows : ∀ i, H i ≤ J i
  gap : ∀ i, 0 < i → H i < J i → r J i ≤ r J (i+1) + g i
  avg : ∀ i, 0 < i → H i < J i → i * r J i ≤ J i

structure Step (H J : Nat → Nat) (a b : Nat) : Prop where
  next : History J
  localCost : ∃ g : Nat → Nat, Contact H J g ∧
    (∀ k, cost H J g 1 k ≤ a) ∧ (∀ k, cost H J g 3 k ≤ b)

inductive Run : (Nat → Nat) → Nat → Nat → Prop where
  | start : Run (fun _ => 0) 0 0
  | step {H J : Nat → Nat} {u v a b : Nat} :
      Run H u v → Step H J a b → Run J (u+a) (v+b)

end CCV.Variance
