import CCV.MixedSchedule.BootSelect

namespace CCV.MixedProbe

open Words Sharing MixedInput Encoding.Extra.Mixed

abbrev Test (k : Nat) := Option (Slots.Mix.Node (k+1)) → Bool

/-- Only permutation rows have a potentially large table. The two probes may coincide. -/
def Locality {k : Nat} (x y : Fin (k+1)) (f : Test k) : Prop :=
  ∀ (a : Nat) (τ σ : Fin (k+1) → Fin (k+1)), τ x = σ x → τ y = σ y →
    f (some (.un (.lin (.perm τ)) a)) = f (some (.un (.lin (.perm σ)) a))

/-- Virtual input prefix: first the encoded tape, then the existing panel in row order. -/
def span (m n N : Nat) := inputs m n N + MixedInput.width n

def addr (m n N i j : Nat) := inputs m n N + index n i j

structure Connected {m n N : Nat} (b : Data m n N) (ρ : Env) : Prop where
  raw : Matches b ρ
  cell : ∀ i, i < bands n → ∀ j, j < pitch n → ρ (addr m n N i j) = output b i j

abbrev Fields := Bool → Nat → Option Nat → Option Nat → Expr

end CCV.MixedProbe
