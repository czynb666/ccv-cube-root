import CCV.MixedBoot.Base

namespace CCV.MixedBoot

open Words MixedSchedule Encoding.Extra.Mixed

variable {m P a : Nat} (hn : 3 ≤ a+1) {b : Data m P (a+1)}

/-- Every selected row inherits its local bound; unused rows represent 0/1. -/
theorem sample_short (ha : MixedInput.ok b = true) (i : Fin (pad P)) (c : Fin (a+1)) :
    Boot.Short (4*ell P (a+1)+11) (Boot.sample hn b i c) := by
  by_cases hi : i.val < (MixedInput.boot hn b).length
  · obtain ⟨r, j, he, hj⟩ := Boot.cover hn ha hi
    rw [Boot.sample, Boot.locate hn ha he hj]
    have ht : a+1 ≤ 2^ell P (a+1) := Nat.le_trans
      (by omega : a+1 ≤ coords P (a+1) + (a+1) + stages P + 8) (Series.rounds_cover _)
    exact Boot.chunk_short hn ht (MixedInput.records b r) j.val c
  rw [Boot.sample, List.getElem?_eq_none (Nat.le_of_not_gt hi)]
  cases c using Fin.cases <;> exact Boot.Short.zero _

/-- The non-strict magnitude bound needs one extra position below the sign. -/
theorem sample_fits (ha : MixedInput.ok b = true) (i : Fin (pad P)) (c : Fin (a+1)) :
    Series.Signed (shortWidth P (a+1)) (Boot.sample hn b i c).num ∧
      (Boot.sample hn b i c).den < 2^shortWidth P (a+1) := by
  have h := sample_short hn ha i c
  have hx : (Boot.sample hn b i c).num.natAbs < 2^(shortWidth P (a+1)-1) :=
    Nat.lt_of_le_of_lt h.1 (Nat.pow_lt_pow_right (by decide) (by unfold shortWidth; omega))
  refine ⟨?_, Nat.lt_of_le_of_lt h.2 (Nat.pow_lt_pow_right (by decide) (by unfold shortWidth; omega))⟩
  unfold Series.Signed Series.radix
  omega

theorem num_sval (ha : MixedInput.ok b = true) (i : Fin (pad P)) (c : Fin (a+1)) :
    sval b.env (shortWidth P (a+1)) (num hn m i c) = (Boot.sample hn b i c).num := by
  have hf := (sample_fits hn ha i c).1
  unfold Series.Signed Series.radix at hf
  simp only [Int.natCast_pow, Int.cast_ofNat_Int] at hf
  refine Eq.trans (word_sval (v := BitVec.ofInt (shortWidth P (a+1)) (Boot.sample hn b i c).num) ?_)
    (BitVec.toInt_ofInt_eq_self (Nat.succ_pos _) hf.1 hf.2)
  intro j _
  exact Boot.field_eval hn ha i fun v =>
    (BitVec.ofInt (shortWidth P (a+1)) (Boot.raw v c).num).getLsbD j

theorem denominator_val (ha : MixedInput.ok b = true) (i : Fin (pad P)) (c : Fin (a+1)) :
    val b.env (shortWidth P (a+1)) (Boot.denominator hn m i c) = (Boot.sample hn b i c).den := by
  refine Eq.trans (Encoding.Extra.val_congr (σ := b.env) ?_)
    (Encoding.Extra.val_binary _ (sample_fits hn ha i c).2)
  intro j _
  exact Boot.field_eval hn ha i fun v => Encoding.Extra.digit (Boot.raw v c).den j

/-- Extending the two short fields preserves the operands of the single rounding. -/
theorem quant_val {s w p : Nat} (ρ : Nat → Bool) (x y : Word) (q : Rat)
    (hs : s ≤ w) (hp : p < w) (hx : sval ρ s x = q.num) (hy : val ρ s y = q.den) :
    sval ρ (2*w+1) (quant s w p x y) = Spin.Grid.code (2^p) q := by
  have hd : val ρ w (Wire.low s y) = q.den := by rw [Wire.low_val, Nat.min_eq_left hs, hy]
  have hpos : 0 < val ρ w (Wire.low s y) := hd.symm ▸ q.den_pos
  rw [quant, Bits.gridTwos_val ρ _ _ hpos, sval_signPad ρ hs, hx, hd, Wire.unit_val, ite_eq_left hp]
  rfl

theorem formula_val (ha : MixedInput.ok b = true) (i : Fin (pad P)) (c : Fin (a+1)) :
    sval b.env (2*width P (a+1)+1) (formula hn m i c) =
      Spin.Grid.code (grid P (a+1)) (Boot.sample hn b i c) :=
  quant_val b.env _ _ _ (show shortWidth P (a+1) ≤ width P (a+1) by unfold shortWidth width bits; omega)
    (show bits P (a+1) < width P (a+1) by unfold width; omega)
    (num_sval hn ha i c) (denominator_val hn ha i c)

theorem formula_eq (ha : MixedInput.ok b = true) (i : Fin (pad P)) (c : Fin (a+1))
    {j : Nat} (hj : j < width P (a+1)) :
    (formula hn m i c j).eval b.env = (Boot.expr hn m i c j).eval b.env := by
  have hw : width P (a+1) ≤ 2*width P (a+1)+1 := by omega
  rw [Boot.low_bit b.env _ hj hw, Boot.low_bit b.env _ hj hw, formula_val hn ha, Boot.expr_val hn ha]

#print axioms sample_short
#print axioms sample_fits
#print axioms num_sval
#print axioms denominator_val
#print axioms quant_val
#print axioms formula_val
#print axioms formula_eq

end CCV.MixedBoot
