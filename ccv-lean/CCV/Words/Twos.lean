import CCV.Words.Grid

namespace CCV.Words.Bits

open Wire
variable {W d : Nat} {x b g : Word}

/-- Negate modulo `2^W` at the original width. Even the most negative input
    has an unsigned magnitude representable in `W` bits. -/
def unpack : Nat → Word → Signed
  | 0, x => ⟨.lit false, x⟩
  | k+1, x => ⟨x k, choose (x k) (sub (rounds (k+1)) (unitAt (k+1)) x) x⟩

theorem unpack_val (ρ : Nat → Bool) (W : Nat) (x : Word) :
    (unpack W x).value ρ W = sval ρ W x := by
  cases W with
  | zero => rfl
  | succ k =>
    have hw : k+1 ≤ 2^rounds (k+1) := Nat.le_of_lt Nat.lt_log2_self
    simp only [unpack, Signed.value, choose_val, sval]
    cases hs : (x k).eval ρ with
    | false => simp [val, hs]
    | true =>
      have hz : val ρ (k+1) (unitAt (k+1)) = 0 := by simp [unit_val]
      have hx : val ρ (k+1) (unitAt (k+1)) < val ρ (k+1) x := by
        rw [hz, val, hs]
        have := Nat.two_pow_pos k
        simp only [Bool.toNat_true, Nat.mul_one]
        omega
      simp only [ite_true]
      rw [val_sub_of_lt ρ hw hx, hz, val, hs, Bool.toNat_true, Nat.mul_one, Nat.pow_succ]
      have := val_lt ρ k x
      omega

theorem unpack_depth (hx : Shallow W x d) :
    Signed.Bounded W (unpack W x) (d + 2*rounds W + 8) := by
  cases W with
  | zero => exact ⟨Nat.zero_le _, hx.mono (by omega)⟩
  | succ k =>
    have hs := hx k (Nat.lt_succ_self _)
    have hm := shallow_sub (rounds (k+1)) (unit_depth (k+1)) hx
    exact ⟨Nat.le_trans hs (by omega), choose_depth (by omega) hm (hx.mono (by omega))⟩

/-- Add one sign position to the magnitude before negating. -/
def pack (W : Nat) (a : Signed) : Word :=
  choose a.sign (sub (rounds (W+1)) (unitAt (W+1)) (low W a.mag)) (low W a.mag)

theorem sval_choose (ρ : Nat → Bool) (W : Nat) (c : Expr) (x y : Word) :
    sval ρ W (choose c x y) = if c.eval ρ then sval ρ W x else sval ρ W y := by
  cases W with
  | zero => simp [sval]
  | succ W =>
    simp only [sval, choose_val]
    cases h : c.eval ρ <;> simp [choose, Expr.eval, h]

theorem pack_val (ρ : Nat → Bool) (W : Nat) (a : Signed) :
    sval ρ (W+1) (pack W a) = a.value ρ W := by
  have hw : W+1 ≤ 2^rounds (W+1) := Nat.le_of_lt Nat.lt_log2_self
  have hz : sval ρ (W+1) (unitAt (W+1)) = 0 := by
    rw [sval, unit_val]
    simp [unitAt, Expr.eval]
  have he : sval ρ (W+1) (low W a.mag) = (val ρ W a.mag : Int) := by
    rw [sval, low_val]
    simp [low, Expr.eval]
  have hf : FitsSigned (W+1) (sval ρ (W+1) (unitAt (W+1)) - sval ρ (W+1) (low W a.mag)) := by
    rw [fitsSigned_succ, hz, he]
    have := val_lt ρ W a.mag
    omega
  rw [pack, sval_choose, sval_sub ρ hw _ _ hf, hz, he, Int.zero_sub, Signed.value]

theorem pack_depth {a : Signed} (ha : Signed.Bounded W a d) :
    Shallow (W+1) (pack W a) (d + 2*rounds (W+1) + 8) := by
  have hx := low_depth (W+1) ha.2
  have hm := shallow_sub (rounds (W+1)) (unit_depth (W+1)) hx
  exact choose_depth (Nat.le_trans ha.1 (by omega)) hm (hx.mono (by omega))

def gridTwos (W : Nat) (x b g : Word) : Word := pack (2*W) (grid W (unpack W x) b g)

theorem gridTwos_val (ρ : Nat → Bool) (x g : Word) (hb : 0 < val ρ W b) :
    sval ρ (2*W+1) (gridTwos W x b g) = roundGrid (sval ρ W x) (val ρ W b) (val ρ W g)
      ((sval ρ W x * (val ρ W g : Int)).natAbs / val ρ W b) := by
  rw [gridTwos, pack_val, grid_val ρ _ _ hb, unpack_val]

theorem gridTwos_depth (hx : Shallow W x d) (hb : Shallow W b d) (hg : Shallow W g d) :
    Shallow (2*W+1) (gridTwos W x b g)
      (d + 2*rounds W + 8 + gridDepth W + 2*rounds (2*W+1) + 8) :=
  pack_depth (grid_depth (unpack_depth hx) (hb.mono (by omega)) (hg.mono (by omega)))

#print axioms unpack_val
#print axioms pack_val
#print axioms gridTwos_val
#print axioms gridTwos_depth

end CCV.Words.Bits
