import CCV.Series.Width
import CCV.Defect.SizeBits

namespace CCV.Series

/-- Only average rows use an input weight. Both endpoints are included. -/
def ValidCodes (B m : Nat) (g : Nat → Row) (w : IVec) : Prop :=
  ∀ i, i < m → ∀ a b, g i = .avg a b → 0 ≤ w i ∧ w i ≤ radix B

variable {B m h : Nat} {g : Nat → Row} {q : Seq} {w : IVec}

theorem code_range {x : Rat} (hx : Grid B x) :
    (0 ≤ encode B x ∧ encode B x ≤ radix B) ↔ 0 ≤ x ∧ x ≤ 1 := by
  rw [← Rat.intCast_le_intCast, ← Rat.intCast_le_intCast (a := encode B x),
    Rat.intCast_zero, hx.cast_encode, radix_cast]
  have hp : 0 < (2:Rat)^B := Rat.pow_pos (by decide)
  constructor
  · intro h
    constructor
    · apply Rat.le_of_mul_le_mul_right _ hp
      rw [Rat.zero_mul]; exact h.1
    · apply Rat.le_of_mul_le_mul_right _ hp
      rw [Rat.one_mul]; exact h.2
  · intro h
    refine ⟨Rat.mul_nonneg h.1 (Rat.le_of_lt hp), ?_⟩
    simpa only [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right h.2 (Rat.le_of_lt hp)

theorem weights_codes (hq : Quantized B m g q) :
    ValidCodes B m g (weightCodes B q) ↔ Weights m g q :=
  ⟨fun h i hi a b e => (code_range (hq i hi a b e)).mp (h i hi a b e),
    fun h i hi a b e => (code_range (hq i hi a b e)).mpr (h i hi a b e)⟩

theorem codes_weights (hw : ValidCodes B m g w) : Weights m g (fromCodes B w) := by
  apply (weights_codes (codes_quantized B m g w)).mp
  rwa [codes_inverse]

theorem rounds_le (m : Nat) : rounds m ≤ m := (rounds_spec m _).mpr (Nat.le_of_lt Nat.lt_two_pow_self)

theorem width_le (B m : Nat) : width B m ≤ (B+3)*B*m + m + 2*B + 6 := by
  unfold width frac expo
  have := rounds_le m
  omega

theorem rounds_bits (m h : Nat) : 40*rounds m ≤ Defect.bits m h := by
  apply Nat.mul_le_mul_left
  rw [rounds_spec]
  exact Nat.le_trans (by unfold Defect.D; omega : m ≤ Defect.D m h)
    ((Defect.bits_ceil_spec m h _).mp (Nat.le_refl _))

/-- A polynomial bound at the actual precision. This is a value width, not circuit cost. -/
theorem width_poly (m h : Nat) : width (Defect.bits m h) m ≤ 2048 * Defect.D m h ^ 3 := by
  let D := Defect.D m h
  have hd : 8 ≤ D := Defect.D_ge_eight m h
  have hm : m ≤ D := by unfold D Defect.D; omega
  have hb : Defect.bits m h ≤ 40 * D := by
    apply Nat.mul_le_mul_left
    exact (Defect.bits_ceil_spec m h _).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
  have h1 : Defect.bits m h + 3 ≤ 41 * D := by omega
  have hf : (Defect.bits m h + 3) * Defect.bits m h * m ≤ 1640 * D^3 := by
    apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul h1 hb) hm)
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
    exact Nat.le_of_eq (by rw [Nat.mul_mul_mul_comm, Nat.mul_assoc 1640])
  have hD : D ≤ D^3 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (n := D) (by omega) (by decide : 1 ≤ 3)
  apply Nat.le_trans (width_le _ _)
  change _ ≤ 2048*D^3
  omega

#print axioms codes_weights
#print axioms rounds_bits
#print axioms width_poly

end CCV.Series
