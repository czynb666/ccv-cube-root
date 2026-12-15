import CCV.Series.Width
import CCV.Words.Carry
import CCV.Words.Shift

namespace CCV.SeriesDag
open Series

variable {W : Nat} {z : Int}

theorem alu_fits (hw : 0 < W) (hz : Signed W z) : Words.FitsSigned W z := by
  cases W with
  | zero => omega
  | succ n => exact (Words.fitsSigned_succ n z).mpr hz

private theorem val_emod (ρ : Nat → Bool) (W : Nat) (f : Words.Word) :
    (Words.val ρ W f : Int) % radix W = Words.sval ρ W f % radix W := by
  rcases Words.val_eq_sval ρ W f with h | h
  · rw [h]
  · rw [h, radix, Int.add_emod_right]

/-- Biasing both residues makes them comparable in the unsigned interval. -/
private theorem recover (ρ : Nat → Bool) (f : Words.Word) (hz : Words.FitsSigned W z)
    (he : (Words.val ρ W f : Int) = z % radix W) : Words.sval ρ W f = z := by
  have hf := Words.sval_fits ρ W f
  have eq : (Words.sval ρ W f + Words.signedBias W) % radix W =
      (z + Words.signedBias W) % radix W := by
    rw [Int.add_emod, Int.add_emod z, ← val_emod, he, Int.emod_emod]
  rw [radix, Int.emod_eq_of_lt hf.1 hf.2, Int.emod_eq_of_lt hz.1 hz.2] at eq
  omega

private theorem val_digits (ρ : Nat → Bool) {n : Nat} (hn : n < 2^W) :
    Words.val ρ W (fun i => .lit (n.testBit i)) = n := by
  induction W generalizing n with
  | zero => simp [Words.val] at *; omega
  | succ W ih =>
    rw [Nat.pow_succ] at hn
    have hs (i : Nat) : n.testBit (1+i) = (n/2).testBit i := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
        Nat.div_div_eq_div_mul, Nat.pow_add, Nat.pow_one]
    rw [Nat.add_comm W 1, Words.Wire.split_val, Nat.pow_one]
    simp only [hs, ih (n := n/2) (by omega)]
    rw [Words.val, Words.val, Words.Expr.eval, Nat.testBit_eq_decide_div_mod_eq,
      Nat.pow_zero, Nat.div_one]
    by_cases h : n % 2 = 1 <;> simp [h] <;> omega

theorem sval_literal (ρ : Nat → Bool) (hz : Words.FitsSigned W z) :
    Words.sval ρ W (fun i => .lit ((z % radix W).toNat.testBit i)) = z := by
  have hp : 0 < radix W := Int.ofNat_lt.mpr (Nat.two_pow_pos _)
  have hn := Int.emod_nonneg z (radix_ne W)
  have hl := Int.emod_lt_of_pos z hp
  apply recover ρ _ hz
  rw [val_digits ρ (by unfold radix at *; omega), Int.toNat_of_nonneg hn]

theorem sval_shl (ρ : Nat → Bool) (f : Words.Word) (k : Nat)
    (hz : Words.FitsSigned W (Words.sval ρ W f * radix k)) :
    Words.sval ρ W (Words.Wire.push k f) = Words.sval ρ W f * radix k := by
  apply recover ρ _ hz
  rw [Words.Wire.push_val, Nat.mul_comm, Int.natCast_emod, Int.natCast_mul]
  change (Words.val ρ W f : Int) * radix k % radix W = _
  rw [Int.mul_emod, Int.mul_emod (Words.sval ρ W f), val_emod]

#print axioms sval_literal
#print axioms sval_shl

end CCV.SeriesDag
