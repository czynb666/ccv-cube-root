import CCV.Words.Divide
import CCV.Words.Rounding

namespace CCV.Words.Bits

open Wire
variable {H t W d : Nat} {x y q : Word}

/-- One further increment at or above the midpoint, after computing the exact remainder. -/
def adjust (H t : Nat) (x y q : Word) : Word :=
  let r := sub H x (times H t q y)
  choose (ule H t y (add H r r)) (inc H q) q

theorem adjust_val (ρ : Nat → Bool) (ht : 2*divBits W ≤ 2^H)
    (ha : val ρ (divBits W) x < 2^W) (hb : 0 < val ρ (divBits W) y)
    (hq : val ρ (divBits W) q = val ρ (divBits W) x / val ρ (divBits W) y) :
    val ρ (divBits W) (adjust H (divBits W) x y q) =
      roundNat (val ρ (divBits W) x) (val ρ (divBits W) y) (val ρ (divBits W) q) := by
  have hw : divBits W ≤ 2^H := by omega
  have hw1 := Nat.pow_lt_pow_right (a := 2) (by decide) (divBits_gt W)
  have hw0 := Nat.pow_lt_pow_right (a := 2) (by decide) (show W < divBits W by
    have := divBits_gt W; omega)
  obtain ⟨_, hm, _, hd, hi, _⟩ := roundNat_width ha hb hq
  have hp := times_exact ρ ht (Nat.lt_trans hm hw0)
  have hr := val_sub_of_le ρ hw (x := x) (y := times H (divBits W) q y)
    (by rw [hp]; exact (roundNat_floor hb hq).1)
  rw [hp] at hr
  rw [Nat.two_mul] at hd
  rw [adjust, choose_val, eval_ule ρ hw, val_add ρ hw, hr, Nat.mod_eq_of_lt (Nat.lt_trans hd hw1),
    inc_val ρ hw (Nat.lt_trans hi hw1)]
  simp [roundNat, Nat.two_mul]

theorem adjust_depth (ht : 2*t ≤ 2^H)
    (hx : Shallow t x d) (hy : Shallow t y d) (hq : Shallow t q d) :
    Shallow t (adjust H t x y q) (d + 5*layer H) := by
  have hw : t ≤ 2^H := by omega
  have hp := times_depth ht hq hy
  have hr := minus_depth H (hx.mono (by omega)) hp
  have hd := plus_depth hw hr hr
  have hc := compare_depth H (hy.mono (by omega)) hd
  have hi : Shallow t (inc H q) (d + layer H) := plus_depth hw hq (unit_depth 0)
  exact (select_depth H hc (hi.mono (by omega)) (hq.mono (by omega))).mono (by omega)

def nearest (W : Nat) (x y : Word) : Word :=
  adjust (height W) (divBits W) (low W x) (low W y) (divide W x y)

theorem nearest_val (ρ : Nat → Bool) (x : Word) (hb : 0 < val ρ W y) :
    val ρ W (nearest W x y) = roundNat (val ρ W x) (val ρ W y) (val ρ W x / val ρ W y) := by
  have ha : val ρ (divBits W) (low W x) < 2^W := by rw [pad_val]; exact val_lt ρ W x
  have hy : val ρ (divBits W) (low W y) < 2^W := by rw [pad_val]; exact val_lt ρ W y
  have hp : 0 < val ρ (divBits W) (low W y) := by rwa [pad_val]
  have hq := quotient_val ρ ha hy hp
  have he := adjust_val ρ (room W) ha hp hq
  rw [hq, pad_val, pad_val] at he
  exact read_val ρ he (Nat.lt_of_le_of_lt (roundNat_le hb rfl) (val_lt ρ W x))

def nearestDepth (W : Nat) := divideDepth W + 5*layer (height W)

theorem nearest_depth (hx : Shallow W x d) (hy : Shallow W y d) :
    Shallow W (nearest W x y) (d + nearestDepth W) := by
  have hx' := low_depth (divBits W) hx
  have hy' := low_depth (divBits W) hy
  have hq := quotient_depth hx' hy'
  have he := adjust_depth (room W) (hx'.mono (by omega)) (hy'.mono (by omega)) hq
  rw [nearestDepth, ← Nat.add_assoc]
  have := divBits_gt W
  exact fun i hi => he i (by omega)

#print axioms adjust_val
#print axioms nearest_val
#print axioms nearest_depth

end CCV.Words.Bits
