import CCV.Mantissa.Compiled

namespace CCV.Mantissa
open Words Sharing Defect

abbrev Engine := Lines → Build Lines

/-- Interface for a separately compiled integer series circuit. It is specified
    on arbitrary B-bit inputs, with no reference to states, stages or answers. -/
def Computes (v : Trace) (ρ : Env) (base : Nat) (G : Net) (m B : Nat)
    (emit : Engine) (cost depth : Nat) : Prop :=
  ∀ b, base ≤ b → ∀ d q w, Codes v ρ b d B m q w →
    Spec v b (emit q) cost (fun u =>
      Codes v ρ (b+cost) (d+depth) (factorWidth B m) m u (numerator G m B w))

variable {v : Trace} {ρ : Env} {base b d m B W w i cost depth : Nat} {G : Net}
  {emit : Engine} {q : Lines} {z : Series.IVec}

theorem input_range (h : Codes v ρ b d B m q z) (hi : i < m) :
    0 ≤ Series.fromCodes B z i ∧ Series.fromCodes B z i ≤ 1 := by
  obtain ⟨n,hn,e⟩ := h i hi
  have hp : (0 : Rat) < 2^B := Rat.pow_pos (by decide)
  rw [Series.fromCodes, Series.decode, ← e, Rat.intCast_natCast]
  have hl : (n : Rat) < 2^B := by
    simpa only [Rat.natCast_pow, Rat.natCast_ofNat] using Rat.natCast_lt_natCast.mpr hn.fit
  constructor
  · exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hp))
  · apply Rat.le_of_mul_le_mul_right _ hp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hp), Rat.one_mul]
    exact Rat.le_of_lt hl

theorem numerator_range (hg : Ordered G m) (hu : tau B ≤ 1/32)
    (h : Codes v ρ b d B m q z) (hi : i < m) :
    0 < numerator G m B z i ∧ (numerator G m B z i).toNat < 2^factorWidth B m := by
  obtain ⟨_,hs⟩ := taylor_pointwise hg B (Series.fromCodes B z)
    (fun _ hj => input_range h hj)
  obtain ⟨lo,up⟩ := (hs i hi).2.poly_range hu
  have he := Series.integer_taylor hg (Series.codes_quantized B m (Series.layout G) z) hi
  simp only [Series.integerPoly, Series.codes_inverse] at he
  have r := scaled_factor he lo up
  exact ⟨r.1,r.2.1⟩

/-- A positive signed word already contains the unsigned numerator in its low
    positions. There is no conversion gate or division at this boundary. -/
theorem low_signed {u : Bus} {x : Word} {a : Int}
    (hx : Sharing.Rep v ρ b d W u x) (he : sval ρ W x = a)
    (hw : w ≤ W) (hp : 0 < a) (hf : a.toNat < 2^w) : Code v ρ b d w u a := by
  have hv : val ρ W x = a.toNat := by
    have hlt := val_lt ρ W x
    rcases val_eq_sval ρ W x with h | h <;> omega
  refine ⟨a.toNat,⟨x,hx.take hw,?_⟩,Int.toNat_of_nonneg (Int.le_of_lt hp)⟩
  rw [Wire.narrow ρ x hw, hv, Nat.mod_eq_of_lt hf]

theorem computes_of_signed (hg : Ordered G m) (hu : tau B ≤ 1/32) (hw : factorWidth B m ≤ W)
    (hp : ∀ b, base ≤ b → ∀ d q w, Codes v ρ b d B m q w →
      Spec v b (emit q) cost (fun u => ∀ i, i < m → ∃ x,
        Sharing.Rep v ρ (b+cost) (d+depth) W (u i) x ∧ sval ρ W x = numerator G m B w i)) :
    Computes v ρ base G m B emit cost depth := by
  intro b hb d q w h
  apply (hp b hb d q w h).map
  intro u hu' i hi
  obtain ⟨_,hx,he⟩ := hu' i hi
  obtain ⟨hpos,hfit⟩ := numerator_range hg hu h hi
  exact low_signed hx he hw hpos hfit

#print axioms numerator_range
#print axioms low_signed
#print axioms computes_of_signed

end CCV.Mantissa
