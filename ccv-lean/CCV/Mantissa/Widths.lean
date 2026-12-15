import CCV.Mantissa.Pipeline
import CCV.Mantissa.Repr
import CCV.Mantissa.Update
import CCV.Series.Main

namespace CCV.Mantissa
open Words Words.Bits Sharing Defect

variable {v : Trace} {ρ : Env} {base b d B j h m cost depth : Nat} {G : Net}
  {a : Lines} {z : Series.IVec} {emit : Engine}

theorem Codes.valid (hz : Codes v ρ b d B m a z) (g : Nat → Series.Row) :
    Series.ValidCodes B m g z := by
  intro i hi _ _ _
  obtain ⟨n,hn,he⟩ := hz i hi
  rw [← he]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (Nat.le_of_lt hn.fit)⟩

theorem codes_verified (hg : Ordered G m) (hz : Codes v ρ b d B m a z) :
    Series.Correct B m (Series.layout G) (Series.fromCodes B z) z :=
  Series.verified_codes (Series.layout_topo hg) (hz.valid _)

theorem factor_le_series (B : Nat) (hm : 0 < m) : factorWidth B m ≤ Series.width B m := by
  have := Series.output_le B hm
  unfold factorWidth Series.width
  omega

/-- A signed Series implementation can use the existing NoOverflow theorem
    directly. The width comparison is needed only where there is a row. -/
theorem computes_of_series (hg : Ordered G m) (hu : tau B ≤ 1/32)
    (hp : ∀ b, base ≤ b → ∀ d q z, Codes v ρ b d B m q z →
      Series.NoOverflow B m (Series.layout G) z →
      Spec v b (emit q) cost (fun u => ∀ i, i < m → ∃ x,
        Sharing.Rep v ρ (b+cost) (d+depth) (Series.width B m) (u i) x ∧
          sval ρ (Series.width B m) x = numerator G m B z i)) :
    Computes v ρ base G m B emit cost depth := by
  intro b hb d q z hz
  apply (hp b hb d q z hz (codes_verified hg hz).bounded).map
  intro u hu' i hi
  obtain ⟨_,hx,he⟩ := hu' i hi
  obtain ⟨hpos,hfit⟩ := numerator_range hg hu hz hi
  exact low_signed hx he (factor_le_series B (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)) hpos hfit

/-- Common upper bound before divider padding, independent of the stage index. -/
def span (m B h : Nat) :=
  thetaWidth (alignWidth B h) B + 2 * updateWidth B (factorWidth B m) + 2 * (h+1) + 1

theorem span_bounds (hj : j ≤ h) (m B : Nat) :
    let t := span m B h
    thetaWidth (alignWidth B j) B ≤ t ∧ 2*max B (factorWidth B m) ≤ t ∧
    updateWidth B (factorWidth B m) ≤ t ∧ updateKBits (j+1) ≤ t ∧
    2*j ≤ t ∧ alignWidth B j ≤ t := by
  have hn : 2*(j+1) ≠ 0 := by omega
  have he := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.log2_self_le hn)
  dsimp only [span, thetaWidth, alignWidth, updateWidth, updateKBits]
  omega

theorem temporary_widths (hj : j ≤ h) (m B : Nat) :
    let t := span m B h
    let w := factorWidth B m
    let a := thetaWidth (alignWidth B j) B
    let u := updateWidth B w
    alignWidth B j < a ∧ B < a ∧ a < divBits a ∧
    B+w ≤ 2*max B w ∧ 2*max B w ≤ 2*divBits u ∧ B+2 ≤ divBits u ∧
    updateKBits j ≤ updateKBits (j+1) ∧ updateKBits (j+1) ≤ t ∧
    2*divBits a ≤ 10*(t*t) ∧ 2*divBits u ≤ 10*(t*t) := by
  obtain ⟨ha,_,hu,hk,_⟩ := span_bounds hj m B
  obtain ⟨l,r,p,h1,_⟩ := theta_widths (alignWidth B j) B
  obtain ⟨e,f,g,h2,_⟩ := update_widths B (factorWidth B m)
  exact ⟨l,r,p,e,f,g,updateKBits_mono j,hk,
    Nat.le_trans h1 (Nat.mul_le_mul_left 10 (Nat.mul_le_mul ha ha)),
    Nat.le_trans h2 (Nat.mul_le_mul_left 10 (Nat.mul_le_mul hu hu))⟩

theorem span_bound (m h : Nat) : span m (bits m h) h ≤ 4300 * D m h ^ 3 := by
  have hp := D_ge_eight m h
  have hd : D m h ≤ D m h ^ 3 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (n := D m h) (by omega) (by decide : 1 ≤ 3)
  have hb : bits m h ≤ 40 * D m h := Nat.mul_le_mul_left 40
    ((bits_ceil_spec m h _).mpr (Nat.le_of_lt Nat.lt_two_pow_self))
  have hh : h ≤ D m h := by unfold D; omega
  have hf : factorWidth (bits m h) m ≤ 2048 * D m h ^ 3 := by
    by_cases hm : 0 < m
    · exact Nat.le_trans (factor_le_series _ hm) (Series.width_poly _ _)
    · have hm0 := Nat.eq_zero_of_not_pos hm
      subst m
      simp only [factorWidth, Series.outputScale, Nat.mul_zero]
      omega
  unfold span thetaWidth alignWidth updateWidth
  omega

#print axioms codes_verified
#print axioms computes_of_series
#print axioms temporary_widths
#print axioms span_bound

end CCV.Mantissa
