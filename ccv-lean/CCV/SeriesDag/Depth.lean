import CCV.SeriesDag.Size

namespace CCV.SeriesDag
open Sharing Series

variable {H t W n L : Nat}

private theorem tree_bound (hl : 0 < L) (hh : H ≤ L) (ht : t ≤ L) :
    sumTreeD H t ≤ 7*L^2 := by
  have ha : addD H ≤ 7*L := by unfold addD; omega
  rw [Nat.pow_two]
  exact Nat.le_trans (Nat.mul_le_mul ht ha) (Nat.le_of_eq (Nat.mul_left_comm L 7 L))

theorem zsumD_quadratic (hl : 0 < L) (hw : rounds W ≤ L) (hn : rounds n ≤ L) :
    zsumD W n ≤ 7*L^2 := tree_bound hl hw hn

theorem zdotD_quadratic (hl : 0 < L) (hw : dotH W n ≤ L) (hn : rounds n ≤ L) :
    zdotD W n ≤ 15*L^2 := by
  have h1 := tree_bound hl hw hw
  have h2 := tree_bound hl hw hn
  have hp : 0 < L^2 := Nat.pow_pos hl
  unfold zdotD dotWordD mulWordD shiftedPartialD sumWideD
  omega

/-- Covers the temporary width of either dot product, including its sum guard bits. -/
def span (B m : Nat) := 2*width B m + m + B + 1

theorem span_widths (B m : Nat) :
    2*width B m + rounds m ≤ span B m ∧ 2*width B m + rounds B ≤ span B m := by
  have := rounds_le m
  have := rounds_le B
  unfold span
  omega

private theorem layer_bounds (B m : Nat) (hl : 0 < L) (hs : rounds (span B m) ≤ L) :
    let W := width B m
    decodeD m ≤ 5*L^2 ∧ imatD W ≤ 21*L^2 ∧ dblD W m ≤ 23*L^2 ∧
      Table.stepD B m ≤ 57*L^2 ∧ substD B m ≤ 8*L^2 := by
  intro W
  have small {u : Nat} (hu : u ≤ span B m) : rounds u ≤ L :=
    (rounds_spec u L).mpr (Nat.le_trans hu ((rounds_spec _ _).mp hs))
  have hm : rounds m ≤ L := small (by unfold span; omega)
  have hw : rounds W ≤ L := small (by unfold span W; omega)
  have hb : rounds B ≤ L := small (by unfold span; omega)
  have hk : rounds (B+1) ≤ L := small (by unfold span; omega)
  have hm' := Nat.le_trans (rounds_le (rounds m)) hm
  have dotm := zdotD_quadratic (W := W) hl (small (span_widths B m).1) hm
  have dotb := zdotD_quadratic (W := W) hl (small (span_widths B m).2) hb
  have sum := zsumD_quadratic hl hw hm
  have sub := zsumD_quadratic hl hw hk
  have hl2 : L ≤ L^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right L hl
  change _ ∧ _ ∧ _ ∧ Table.rowD W B m + zdotD W m ≤ _ ∧ pushD + zsumD W (B+1) ≤ _
  unfold decodeD Layout.height imatD imatPickD lowD dblD pushD Table.rowD Table.invD
    Table.maskedD chooseD subD addD
  omega

/-- The two old-power products are parallel. In the table, parallel rows
    share the same right-hand side; only the orders are serial. -/
theorem binaryD_bound (B m : Nat) :
    binaryD B m ≤ (34 + 23*rounds m + 57*B) * rounds (span B m)^2 := by
  let L := rounds (span B m)
  have hl : 0 < L := by
    have hc : span B m ≤ 2^L := rounds_cover _
    have hw := width_pos B m
    by_cases hz : L = 0
    · rw [hz,Nat.pow_zero,span] at hc
      omega
    · omega
  obtain ⟨hd,hi,hg,ht,hs⟩ := layer_bounds B m hl (Nat.le_refl _)
  have a := Nat.mul_le_mul_left (rounds m) hg
  have b := Nat.mul_le_mul_left B ht
  rw [← Nat.mul_assoc, Nat.mul_comm (rounds m) 23] at a
  rw [← Nat.mul_assoc, Nat.mul_comm B 57] at b
  rw [binaryD, evalD, geomD, tableD, Nat.add_mul, Nat.add_mul]
  unfold L at hd hi hs a b
  omega

abbrev logD (m h : Nat) := Words.Bits.rounds (Defect.D m h)

theorem span_bound (m h : Nat) : span (Defect.bits m h) m ≤ 8192 * Defect.D m h ^ 3 := by
  have hp := Defect.D_ge_eight m h
  have hm : m ≤ Defect.D m h := by unfold Defect.D; omega
  have hd : Defect.D m h ≤ Defect.D m h ^ 3 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (n := Defect.D m h) (by omega) (by decide : 1 ≤ 3)
  have hb : Defect.bits m h ≤ 40 * Defect.D m h := Nat.mul_le_mul_left 40
    ((Defect.bits_ceil_spec m h _).mpr (Nat.le_of_lt Nat.lt_two_pow_self))
  have hw := width_poly m h
  unfold span
  omega

theorem span_log (m h : Nat) : rounds (span (Defect.bits m h) m) ≤ 16 * logD m h := by
  have hr : 0 < logD m h := Nat.succ_pos _
  have hd : Defect.D m h ≤ 2^logD m h := Nat.le_of_lt Nat.lt_log2_self
  apply (rounds_spec _ _).mpr
  apply Nat.le_trans (span_bound m h)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 3))
  rw [show (8192 : Nat) = 2^13 by decide, ← Nat.pow_mul, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem binaryD_cubic (m h : Nat) :
    binaryD (Defect.bits m h) m ≤ 600000 * logD m h ^ 3 := by
  let R := logD m h
  have hr : 0 < R := Nat.succ_pos _
  have hd : Defect.D m h ≤ 2^R := Nat.le_of_lt Nat.lt_log2_self
  have hm : rounds m ≤ R := (rounds_spec _ _).mpr (Nat.le_trans (by unfold Defect.D; omega) hd)
  have hb : Defect.bits m h ≤ 40*R := Nat.mul_le_mul_left 40 ((Defect.bits_ceil_spec m h _).mpr hd)
  have ht : 34 + 23*rounds m + 57*Defect.bits m h ≤ 2337*R := by omega
  apply Nat.le_trans (binaryD_bound _ _)
  apply Nat.le_trans (Nat.mul_le_mul ht (Nat.pow_le_pow_left (span_log m h) 2))
  rw [Nat.mul_pow, Nat.mul_mul_mul_comm, show logD m h ^ 3 = R * logD m h ^ 2 from Nat.pow_succ']
  exact Nat.mul_le_mul_right _ (by decide)

theorem evalD_cubic (m h : Nat) : evalD (Defect.bits m h) m ≤ 600000 * logD m h ^ 3 :=
  Nat.le_trans (Nat.le_add_left _ _) (binaryD_cubic m h)

theorem portsD_cubic (m h : Nat) :
    Mantissa.circuitD m h (sourceDepth m (Defect.bits m h)) ≤
      (h+1) * ((600000 + 1184*16^3) * logD m h ^ 3) := by
  have hs : sourceDepth m (Defect.bits m h) ≤ 600000 * logD m h ^ 3 := by
    apply Nat.le_trans _ (binaryD_cubic m h)
    exact Nat.add_le_add_right (Nat.succ_le_succ (Nat.zero_le _)) _
  apply Nat.le_trans (Mantissa.circuitD_cubic m h _)
  rw [Nat.mul_pow, ← Nat.mul_assoc 1184, Nat.add_mul 600000, Nat.mul_add (h+1)]
  exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_succ _) hs) _

#print axioms zsumD_quadratic
#print axioms zdotD_quadratic
#print axioms span_bound
#print axioms binaryD_bound
#print axioms binaryD_cubic
#print axioms evalD_cubic
#print axioms portsD_cubic

end CCV.SeriesDag
