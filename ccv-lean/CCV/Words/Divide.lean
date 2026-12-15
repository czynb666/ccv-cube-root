import CCV.Words.Correct
import CCV.Words.Leading

namespace CCV.Words.Bits

open Wire
variable {W j d : Nat} {x y : Word}

/-- These depend on the input width only. `2^rounds W` is `divLength W`. -/
def rounds (W : Nat) := W.log2 + 1
def height (W : Nat) := 2 * rounds W + 4

theorem room (W : Nat) : 2 * divBits W ≤ 2 ^ height W := by
  have hw : W < 2 ^ rounds W := Nat.lt_log2_self
  exact divBits_height (Nat.le_of_lt hw)

theorem room' (W : Nat) : divBits W ≤ 2 ^ height W := by have := room W; omega

theorem pad_val (ρ : Nat → Bool) (x : Word) (W : Nat) :
    val ρ (divBits W) (low W x) = val ρ W x := by
  have := divBits_gt W
  rw [low_val, Nat.min_eq_left (by omega)]

theorem read_val (ρ : Nat → Bool) {a : Nat} (he : val ρ (divBits W) x = a) (ha : a < 2^W) :
    val ρ W x = a := by
  have := divBits_gt W
  rw [narrow ρ _ (show W ≤ divBits W by omega), he, Nat.mod_eq_of_lt ha]

def branch (W : Nat) (x y : Word) (j : Nat) : Word :=
  if j < W then fixed (height W) (divBits W) (j+1) (rounds W) x
    (divisor (height W) (divBits W) W y j)
  else fun _ => .lit false

/-- Even inactive branches have a valid divisor. Leaves beyond `W` are just padding. -/
theorem branch_val (ρ : Nat → Bool) (ha : val ρ (divBits W) x < 2^W)
    (hy : val ρ (divBits W) y < 2^W) (hj : j < W) :
    val ρ (divBits W) (branch W x y j) = val ρ (divBits W) x /
      val ρ (divBits W) (divisor (height W) (divBits W) W y j) := by
  have := divBits_gt W
  obtain ⟨hl, hu⟩ := divisor_valid ρ (room' W) (by omega) hy hj
  obtain ⟨hk, hk', _⟩ := divLength_spec (show 0 < W by omega)
  rw [branch, ite_eq_left hj]
  apply fixed_floor ρ (room W) ha (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hl)
    (Nat.le_of_lt hu) _ hj hk hk'
  rw [Nat.pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 hl

def quotient (W : Nat) (x y : Word) : Word :=
  pick (threshold (height W) (divBits W) W y) (branch W x y) (rounds W) 0

theorem quotient_val (ρ : Nat → Bool) (ha : val ρ (divBits W) x < 2^W)
    (hy : val ρ (divBits W) y < 2^W) (hb : 0 < val ρ (divBits W) y) :
    val ρ (divBits W) (quotient W x y) = val ρ (divBits W) x / val ρ (divBits W) y := by
  have := divBits_gt W
  have hk : W < 2^rounds W := Nat.lt_log2_self
  obtain ⟨j, hj, _, _, he, hp⟩ := leading_val ρ (room' W) (by omega) (Nat.le_of_lt hk) hy hb
    (branch W x y)
  rw [quotient, hp, branch_val ρ ha hy hj, he]

/-- `W`-bit operands and result. All numerical inputs are bit expressions. -/
def divide (W : Nat) (x y : Word) : Word := quotient W (low W x) (low W y)

theorem divide_val (ρ : Nat → Bool) (x : Word) (hb : 0 < val ρ W y) :
    val ρ W (divide W x y) = val ρ W x / val ρ W y := by
  apply read_val ρ _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (val_lt ρ W x))
  rw [divide, quotient_val ρ (by rw [pad_val]; exact val_lt ρ W x)
    (by rw [pad_val]; exact val_lt ρ W y) (by rwa [pad_val]), pad_val, pad_val]

theorem branch_depth (hx : Shallow (divBits W) x d) (hy : Shallow (divBits W) y d) (j : Nat) :
    Shallow (divBits W) (branch W x y j)
      (d + rounds W * (2 * layer (height W)) + 7 * layer (height W)) := by
  unfold branch
  split
  · have hy' : Shallow (divBits W) (divisor (height W) (divBits W) W y j)
        (d + layer (height W)) := (divisor_depth _ _ hy _).mono (by unfold layer; omega)
    have hf := fixed_depth (room W) (hx.mono (by omega)) hy' (j+1) (rounds W)
    exact hf.mono (by omega)
  · exact fun _ _ => Nat.zero_le _

def divideDepth (W : Nat) : Nat :=
  rounds W * (2 * layer (height W)) + 7 * layer (height W) + rounds W * 3

theorem quotient_depth (hx : Shallow (divBits W) x d) (hy : Shallow (divBits W) y d) :
    Shallow (divBits W) (quotient W x y) (d + divideDepth W) := by
  have h : 2 * height W + 4 ≤ layer (height W) := by unfold layer; omega
  unfold quotient divideDepth
  rw [← Nat.add_assoc, ← Nat.add_assoc]
  exact pick_depth (fun i => Nat.le_trans (threshold_depth _ _ hy i) (by omega))
    (branch_depth hx hy) _ _

theorem divide_depth (hx : Shallow W x d) (hy : Shallow W y d) :
    Shallow W (divide W x y) (d + divideDepth W) := by
  intro i hi
  have := divBits_gt W
  exact quotient_depth (low_depth (divBits W) hx) (low_depth _ hy) i (by omega)

#print axioms room
#print axioms branch_val
#print axioms divide_val
#print axioms divide_depth

end CCV.Words.Bits
