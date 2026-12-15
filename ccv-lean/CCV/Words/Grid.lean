import CCV.Words.Nearest

namespace CCV.Words.Bits

open Wire

/-- The width counts magnitude bits; either sign encodes the integer zero. -/
structure Signed where
  sign : Expr
  mag : Word

def Signed.value (ρ : Nat → Bool) (W : Nat) (x : Signed) : Int :=
  if x.sign.eval ρ then -(val ρ W x.mag : Int) else (val ρ W x.mag : Int)

def Signed.Bounded (W : Nat) (x : Signed) (d : Nat) : Prop :=
  x.sign.depth ≤ d ∧ Shallow W x.mag d

theorem Signed.abs (ρ : Nat → Bool) (W : Nat) (x : Signed) :
    (x.value ρ W).natAbs = val ρ W x.mag := by
  unfold value
  split <;> simp

variable {W d : Nat} {x : Signed} {b g : Word}

/-- For input `x/b` and grid `1/g`, return the signed integer index of the chosen point. -/
def grid (W : Nat) (x : Signed) (b g : Word) : Signed :=
  ⟨x.sign, nearest (2*W) (times (rounds (2*W)) W x.mag g) (low W b)⟩

theorem grid_val (ρ : Nat → Bool) (x : Signed) (g : Word) (hb : 0 < val ρ W b) :
    (grid W x b g).value ρ (2*W) = roundGrid (x.value ρ W) (val ρ W b) (val ρ W g)
      ((x.value ρ W * (val ρ W g : Int)).natAbs / val ρ W b) := by
  have ht : 2*W ≤ 2^rounds (2*W) := Nat.le_of_lt Nat.lt_log2_self
  have hy : val ρ (2*W) (low W b) = val ρ W b := by
    rw [low_val, Nat.min_eq_left (by omega)]
  have hp : 0 < val ρ (2*W) (low W b) := by rwa [hy]
  rw [Int.natAbs_mul, Signed.abs, Int.natAbs_natCast]
  simp only [grid, Signed.value, nearest_val ρ _ hp, times_full ρ ht, hy]
  exact (roundGrid_signMag (a := val ρ W x.mag) (g := val ρ W g) hb rfl (x.sign.eval ρ)).symm

theorem grid_half (ρ : Nat → Bool) (x : Signed) (g : Word) (hb : 0 < val ρ W b) :
    2 * gridError (x.value ρ W) (val ρ W b) (val ρ W g) ((grid W x b g).value ρ (2*W)) ≤
      val ρ W b := by
  rw [grid_val ρ x g hb]
  exact roundGrid_half hb rfl

theorem grid_optimal (ρ : Nat → Bool) (x : Signed) (g : Word) (hb : 0 < val ρ W b) (k : Int) :
    let e := gridError (x.value ρ W) (val ρ W b) (val ρ W g)
    let out := (grid W x b g).value ρ (2*W)
    e out ≤ e k ∧ (e out = e k → k.natAbs ≤ out.natAbs) := by
  dsimp only
  rw [grid_val ρ x g hb]
  exact roundGrid_optimal hb rfl k

theorem grid_exact (ρ : Nat → Bool) (x : Signed) (g : Word) (hb : 0 < val ρ W b) {k : Int}
    (hk : x.value ρ W * (val ρ W g : Int) = k * (val ρ W b : Int)) :
    (grid W x b g).value ρ (2*W) = k := by
  rw [grid_val ρ x g hb]
  exact roundGrid_exact hb rfl hk

def gridDepth (W : Nat) := 1 + rounds (2*W) * (2*rounds (2*W)+4) + nearestDepth (2*W)

theorem grid_depth (hx : Signed.Bounded W x d) (hb : Shallow W b d) (hg : Shallow W g d) :
    Signed.Bounded (2*W) (grid W x b g) (d + gridDepth W) := by
  have ht : 2*W ≤ 2^rounds (2*W) := Nat.le_of_lt Nat.lt_log2_self
  have hm := times_full_depth ht hx.2 hg
  have hy := low_depth (2*W) hb
  refine ⟨Nat.le_trans hx.1 (Nat.le_add_right _ _), ?_⟩
  rw [gridDepth, ← Nat.add_assoc, ← Nat.add_assoc]
  exact nearest_depth hm (hy.mono (by omega))

#print axioms grid_val
#print axioms grid_half
#print axioms grid_optimal
#print axioms grid_exact
#print axioms grid_depth

end CCV.Words.Bits
