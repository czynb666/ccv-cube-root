import CCV.MixedKernel.Base

namespace CCV.MixedKernel
open CCV.MixedCoefficients

/-- The same width is used at every gate interface, including intermediate
    results. The two kernels have different widths for their last argument. -/
structure Fits (k b B : Nat) : Prop where
  basis : k ≤ B
  parent : b ≤ B
  det : detBits (k+1) b ≤ B
  inv : invBits (k+1) b ≤ B
  linear : kernelBits (k+1) b (basisBits k) (invBits (k+1) b) ≤ B
  quad : kernelBits (k+1) b (basisBits k) (basisBits k) ≤ B

variable {k b B h p : Nat}

theorem fits_row (hw : rowBits k b h ≤ B) : Fits k b B := by
  have hl : kernelBits (k+1) b (basisBits k) (invBits (k+1) b) ≤ B := by
    dsimp only [rowBits] at hw; omega
  have hq : kernelBits (k+1) b (basisBits k) (basisBits k) ≤ B := by
    dsimp only [rowBits] at hw; omega
  have hj : jordanBits (k+1) (basisBits k) (invBits (k+1) b) ≤ B := by
    dsimp only [kernelBits, linvBits] at hl; omega
  have hi : invBits (k+1) b ≤ B := by unfold jordanBits at hj; omega
  have hk : basisBits k ≤ B := by unfold jordanBits at hj; omega
  unfold invBits at hi
  exact ⟨hk, by omega, by omega, hi, hl, hq⟩

theorem fits_entries (hw : entryBits k p b h ≤ B) : Fits k (loadBits k p b) B :=
  fits_row (h := h) hw

#print axioms fits_entries

end CCV.MixedKernel
