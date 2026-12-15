import CCV.TreeCursor.TwigCore
import CCV.IndexExpr.Subst
import CCV.RowLayout.Format

namespace CCV.TreeCursor.Twig
open Registers Replay Sharing IndexExpr

variable {v : Nat}

/-- Count positive integers below `2^k`, stopping at `r`. The resulting
    divisor never exceeds `r+1`, even for a large variable shift. -/
def place (r k : Expr v) : Expr v :=
  1 + .sum r (.iteLt (.log (.var 0 + 1)) k.wk 1 0)

private theorem place_sum (r k : Nat) :
    1 + total (fun i => if (i+1).log2 < k then 1 else 0) r = min (r+1) (2^k) := by
  induction r with
  | zero =>
    have := Nat.two_pow_pos k
    rw [total]
    omega
  | succ r ih =>
    rw [total, ← Nat.add_assoc, ih]
    simp only [Nat.log2_lt (show r+1 ≠ 0 by omega)]
    split <;> omega

theorem eval_place (r k : Expr v) (z : Nat) (x : Bank v) :
    (place r k).eval z x = min (r.eval z x + 1) (2 ^ k.eval z x) := by
  change 1 + total (fun i => if (i+1).log2 < k.wk.eval z (push i x) then 1 else 0)
    (r.eval z x) = _
  simp only [Expr.eval_wk]
  exact place_sum (r.eval z x) (k.eval z x)

private theorem digit_div (r k : Nat) :
    (Encoding.Extra.digit r k).toNat = r / 2^k % 2 := by
  induction k generalizing r with
  | zero =>
    rw [Encoding.Extra.digit, Nat.pow_zero, Nat.div_one]
    by_cases h : r % 2 = 1 <;> simp [h] <;> omega
  | succ k ih =>
    rw [Encoding.Extra.digit, ih, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 2 (2^k)]

def digit (r k : Expr v) : Expr v := r / place r k % 2

theorem eval_digit (r k : Expr v) (z : Nat) (x : Bank v) :
    (digit r k).eval z x = (Encoding.Extra.digit (r.eval z x) (k.eval z x)).toNat := by
  change r.eval z x / (place r k).eval z x % 2 = _
  rw [eval_place, digit_div]
  by_cases h : 2 ^ k.eval z x ≤ r.eval z x + 1
  · rw [Nat.min_eq_right h]
  · rw [Nat.min_eq_left (by omega), Nat.div_eq_of_lt (Nat.lt_succ_self _),
      Nat.div_eq_of_lt (show r.eval z x < 2 ^ k.eval z x by omega)]

def option (q off : Expr v) : Expr v := .iteLt q 1 1 (digit off (q-1))

theorem eval_option (q off : Expr v) (z : Nat) (x : Bank v) :
    (option q off).eval z x = (RowLayout.optionBit (q.eval z x) (some (off.eval z x))).toNat := by
  change (if q.eval z x < 1 then 1 else (digit off (q-1)).eval z x) = _
  simp only [eval_digit, RowLayout.optionBit, Nat.lt_one_iff]
  split <;> rfl

def bit (value : Expr v) : Code v := leaf (.branch value 1 (.lit false) (.lit true))

theorem tracks_bit (value : Expr v) {z : Nat} {x : Bank v} {src : Bus} {b : Bool}
    (hb : value.eval z x = b.toNat) : Tracks z x src (.lit b) (bit value) := by
  apply Tracks.leaf
  rw [GateExpr.eval, hb]
  cases b <;> rfl

#print axioms eval_place
#print axioms eval_digit
#print axioms eval_option
#print axioms tracks_bit

end CCV.TreeCursor.Twig
