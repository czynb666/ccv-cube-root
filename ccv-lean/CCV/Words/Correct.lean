import CCV.Words.Ladder

namespace CCV.Words.Bits

open Wire
variable {H t W s k d : Nat} {x y q : Word}

def inc (H : Nat) (q : Word) : Word := add H q (unitAt 0)

theorem inc_val (ρ : Nat → Bool) (hw : t ≤ 2^H) (hi : val ρ t q + 1 < 2^t) :
    val ρ t (inc H q) = val ρ t q + 1 := by
  have ht : 0 < t := by
    cases t with
    | zero => rw [Nat.pow_zero] at hi; omega
    | succ => exact Nat.succ_pos _
  rw [inc, val_add ρ hw, unit_val, ite_eq_left ht, Nat.pow_zero, Nat.mod_eq_of_lt hi]

def repair (H t : Nat) (x y q : Word) : Word :=
  let r := inc H q
  choose (ule H t (times H t r y) x) r q

theorem repair_val (ρ : Nat → Bool) (ht : 2*t ≤ 2^H)
    (hi : val ρ t q + 1 < 2^t) (hm : (val ρ t q + 1) * val ρ t y < 2^t) (x : Word) :
    val ρ t (repair H t x y q) =
      if (val ρ t q + 1) * val ρ t y ≤ val ρ t x then val ρ t q + 1 else val ρ t q := by
  have hw : t ≤ 2^H := by omega
  rw [repair, choose_val, eval_ule ρ hw, times_val ρ ht, inc_val ρ hw hi, Nat.mod_eq_of_lt hm]
  simp

theorem repair_depth (ht : 2*t ≤ 2^H)
    (hx : Shallow t x d) (hy : Shallow t y d) (hq : Shallow t q d) :
    Shallow t (repair H t x y q) (d + 4*layer H) := by
  have hr : Shallow t (inc H q) (d + layer H) :=
    plus_depth (by omega) hq (unit_depth 0)
  have hm := times_depth ht hr (hy.mono (by omega))
  have hc := compare_depth H hm (hx.mono (by omega))
  exact (select_depth H hc (hr.mono (by omega)) (hq.mono (by omega))).mono (by omega)

/-- Quotient assuming a fixed divisor bit length `s`, with `2^k` terms. -/
def fixed (H t s k : Nat) (x y : Word) : Word :=
  repair H t x y (approx H t s k x y)

theorem fixed_val (ρ : Nat → Bool) (ht : 2*divBits W ≤ 2^H)
    (ha : val ρ (divBits W) x < 2^W) (hb : 0 < val ρ (divBits W) y)
    (hbu : val ρ (divBits W) y ≤ 2^s) (hs : s ≤ W) (hk : 2^k ≤ 2*W) :
    val ρ (divBits W) (fixed H (divBits W) s k x y) =
      geomDiv (val ρ (divBits W) x) (val ρ (divBits W) y) s (2^k) := by
  have hw := Nat.pow_lt_pow_right (a := 2) (by decide) (divBits_gt W)
  have he := approx_val ρ ht ha hb hbu hs hk
  obtain ⟨_, hi, hm, _⟩ := geomDiv_width ha hb hbu hs (2^k)
  rw [fixed, repair_val ρ ht (by rw [he]; exact Nat.lt_trans hi hw)
    (by rw [he]; exact Nat.lt_trans hm hw), he]
  rfl

theorem fixed_floor (ρ : Nat → Bool) (ht : 2*divBits W ≤ 2^H)
    (ha : val ρ (divBits W) x < 2^W) (hb : 0 < val ρ (divBits W) y)
    (hbu : val ρ (divBits W) y ≤ 2^s) (hub : 2^s ≤ 2 * val ρ (divBits W) y)
    (hs : s ≤ W) (hk : W < 2^k) (hk' : 2^k ≤ 2*W) :
    val ρ (divBits W) (fixed H (divBits W) s k x y) =
      val ρ (divBits W) x / val ρ (divBits W) y := by
  rw [fixed_val ρ ht ha hb hbu hs hk']
  exact geomDiv_eq (Nat.lt_trans ha (Nat.pow_lt_pow_right (by decide) hk)) hb hbu hub

theorem fixed_depth (ht : 2*t ≤ 2^H) (hx : Shallow t x d) (hy : Shallow t y d) (s k : Nat) :
    Shallow t (fixed H t s k x y) (d + k*(2*layer H) + 6*layer H) := by
  have hq := approx_depth ht hx hy s k
  exact (repair_depth ht (hx.mono (by omega)) (hy.mono (by omega)) hq).mono (by omega)

#print axioms repair_val
#print axioms fixed_floor
#print axioms fixed_depth

end CCV.Words.Bits
