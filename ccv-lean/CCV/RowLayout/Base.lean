import CCV.IntegerValue
import CCV.Encoding.Front

namespace CCV.RowLayout
open Model Words Sharing Lift.Scalar

/-- The two contiguous segments are followed by arbitrary auxiliary wires. -/
structure Raw (w n m : Nat) (ρ x : Env) (gs : List BGate) : Prop where
  parsed : Encoding.Parsed w n m ρ gs
  legal : Encoding.Legal gs
  ext : ∀ a, a < m → ρ (n * Encoding.stride w + a) = x a

abbrev Table := Nat → Nat → Words.Expr
abbrev Grid := Nat → Nat → Nat
abbrev Starts := Nat → Nat → Nat → Table

def short (w n m : Nat) := 13 * Encoding.height w n m + 47
def wide (w n m : Nat) := 16 * Encoding.height w n m + 52

structure StartLaw (s : Starts) : Prop where
  eval : ∀ {w n m ρ x gs i}, Raw w n m ρ x gs → i ≤ n → ∀ k,
    (s w n m i k).eval ρ = true ↔ (net x (gs.take i)).rows.length = k
  depth : ∀ {w n m i}, i ≤ n → ∀ k, (s w n m i k).depth ≤ short w n m

def jump : Nat → (Nat → Nat) → Nat → Nat
  | 0, f => f
  | k+1, f => fun i => jump k f (jump k f i)

def Closed (N : Nat) (f : Nat → Nat) := ∀ p, p < N → f p < N

def Links (v : Trace) (ρ : Env) (b d N : Nat) (a : Grid) (f : Nat → Nat) : Prop :=
  ∀ p, p < N → ∀ q, q < N → Bit v ρ b d (a p q) (.lit (decide (f p = q)))

def Hot (N : Nat) (ρ : Env) (t : Table) (f : Nat → Nat) : Prop :=
  ∀ p, p < N → ∀ q, q < N → ((t p q).eval ρ = true ↔ f p = q)

def Ports (n : Nat) (ρ : Env) (t : Table) (f : Nat → Option Nat) : Prop :=
  ∀ p, p < 2*n → ∀ r, r < 11*n → ((t p r).eval ρ = true ↔ f p = some r)

end CCV.RowLayout
