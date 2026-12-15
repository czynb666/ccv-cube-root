import CCV.Series.Scaled
import CCV.Words.ProductsSigned

namespace CCV.SeriesDag
open Series

/-- Only the high part of a two's complement word carries the sign. -/
private theorem split_sval (ρ : Nat → Bool) (x : Words.Word) (k n : Nat) :
    Words.sval ρ (k + (n+1)) x = (Words.val ρ k x : Int) +
      radix k * Words.sval ρ (n+1) (fun i => x (k+i)) := by
  rw [Nat.add_succ, Words.sval, Words.sval, Words.Wire.split_val, Nat.pow_add,
    Int.natCast_add, Int.natCast_mul, Int.natCast_mul, radix, Int.mul_sub]
  cases (x (k+n)).eval ρ <;> simp <;> omega

/-- The discarded low bits are the Euclidean remainder, also for negative inputs.
    Sign extension keeps this valid even when the shift exceeds the word width. -/
theorem sval_ashr (ρ : Nat → Bool) (x : Words.Word) (W k : Nat) :
    Words.sval ρ W (fun i => Words.signPad W x (k+i)) = Words.sval ρ W x / radix k := by
  cases W with
  | zero => simp [Words.sval]
  | succ n =>
    have h := Words.sval_signPad ρ (Nat.le_add_left (n+1) k) x
    rw [← h, split_sval ρ (Words.signPad (n+1) x) k n,
      Int.add_mul_ediv_left _ _ (radix_ne k), radix,
      ← Int.natCast_ediv, Nat.div_eq_of_lt (Words.val_lt ρ k _), Int.natCast_zero,
      Int.zero_add]

#print axioms sval_ashr

end CCV.SeriesDag
