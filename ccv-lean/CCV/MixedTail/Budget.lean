import CCV.MixedTail.Cost
import CCV.MixedTail.Envelope
import CCV.MixedTail.Connect
import CCV.MixedClear.Cost

namespace CCV.MixedTail
open Sharing Series

section Families
variable {m L b p w : Nat → Nat}

theorem outWidth_poly (hm : Poly m) (hL : Poly L) (hb : Poly b) (hp : Poly p) (hw : Poly w) :
    Poly (fun i => outWidth (m i) (L i) (b i) (p i) (w i)) :=
  (temp_poly hm hL hb hp hw).twice.add (Poly.const 1)

theorem codesN_poly (hm : Poly m) (hL : Poly L) (hb : Poly b) (hp : Poly p) (hw : Poly w) :
    Poly (fun i => codesN (m i) (L i) (b i) (p i) (w i)) :=
  (MixedClear.runN_poly (hL.mul hm) hb).add (advanceN_poly hm hL hb hp hw)

theorem family_depth (hm : Poly m) (hL : Poly L) (hb : Poly b) (hp : Poly p) (hw : Poly w) :
    ∃ c, ∀ i, advanceD (m i) (L i) (b i) (p i) (w i) ≤ c * Replay.sizeBits i ^ 3 := by
  have hs := ((((hm.add hL).add hb).add hp).add hw).add (Poly.const 2)
  obtain ⟨k,hk⟩ := (SeriesDag.rounds_short hs).bits
  refine ⟨depthConst*k^3, fun i => Nat.le_trans (advanceD_log3 _ _ _ _ _) ?_⟩
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hk i) _)

end Families

theorem advance_polynomial : ∃ k, ∀ m L b p w,
    advanceN m L b p w ≤ (m+L+b+p+w+2)^k := envelope advanceN advanceN_poly

theorem codes_polynomial : ∃ k, ∀ m L b p w,
    codesN m L b p w ≤ (m+L+b+p+w+2)^k := envelope codesN codesN_poly

theorem width_polynomial : ∃ k, ∀ m L b p w,
    outWidth m L b p w ≤ (m+L+b+p+w+2)^k := envelope outWidth outWidth_poly

def combinedConst := MixedClear.runConst * 2^4 + depthConst

theorem codesD_log4 (m L b p w : Nat) :
    codesD m L b p w ≤ combinedConst * rounds (m+L+b+p+w+2)^4 := by
  let x := m+L+b+p+w+2
  have he : L*m+b+2 ≤ x^2 := by
    have h := Nat.mul_le_mul (show L+1 ≤ x by unfold x; omega) (show m+b+2 ≤ x by unfold x; omega)
    rw [Nat.succ_mul, ← Nat.pow_two] at h
    have := Nat.mul_le_mul_left L (show m ≤ m+b+2 by omega)
    omega
  have hc := rounds_cover x
  have hL : rounds (L*m+b+2) ≤ 2*rounds x := by
    apply (rounds_spec _ _).mpr
    rw [Nat.mul_comm 2 (rounds x), Nat.pow_mul]
    exact Nat.le_trans he (Nat.pow_le_pow_left hc 2)
  have hr : 0 < rounds x := by
    by_cases e : rounds x = 0
    · rw [e, Nat.pow_zero] at hc; unfold x at hc; omega
    · omega
  rw [codesD, combinedConst, Nat.add_mul, Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.add_le_add
    (Nat.le_trans (MixedClear.runD_log4 _ _) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL 4)))
    (Nat.le_trans (advanceD_log3 _ _ _ _ _) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr (by decide))))

theorem codes_family_depth {m L b p w : Nat → Nat}
    (hm : Poly m) (hL : Poly L) (hb : Poly b) (hp : Poly p) (hw : Poly w) :
    ∃ c, ∀ i, codesD (m i) (L i) (b i) (p i) (w i) ≤ c * Replay.sizeBits i ^ 4 := by
  have hs := ((((hm.add hL).add hb).add hp).add hw).add (Poly.const 2)
  obtain ⟨k,hk⟩ := (SeriesDag.rounds_short hs).bits
  refine ⟨combinedConst*k^4, fun i => Nat.le_trans (codesD_log4 _ _ _ _ _) ?_⟩
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hk i) _)

#print axioms advance_polynomial
#print axioms width_polynomial
#print axioms family_depth
#print axioms codes_polynomial
#print axioms codesD_log4
#print axioms codes_family_depth

end CCV.MixedTail
