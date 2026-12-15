import CCV.Series.Balanced
import CCV.Series.Budget
import CCV.Series.RowWidth
import CCV.Series.Product

namespace CCV.Series

/-- Bounds concern concrete integers in the arithmetic recurrences, before any bit lowering. -/
structure NoOverflow (B m : Nat) (g : Nat → Row) (w : IVec) : Prop where
  weights : ValidCodes B m g w
  inputs : ∀ i, i < m → ∀ a b, g i = .avg a b →
    Signed (width B m) (w i) ∧ Signed (width B m) (radix B - w i)
  matrices : ∀ d, d ≤ rounds m → ∀ i, i < m → ∀ j, j < m →
    let U := idbl B m (imat B g w) d
    Signed (width B m) (U.1 i j) ∧ Signed (width B m) (U.2 i j)
  products : ∀ d, d < rounds m → ∀ i, i < m → ∀ j, j < m →
    let U := idbl B m (imat B g w) d
    SumFits (width B m) m (fun k => U.1 i k * U.1 k j) ∧
    SumFits (width B m) m (fun k => U.1 i k * U.2 k j) ∧
    Signed (width B m) (U.2 i j * radix (2^d*B)) ∧
    Signed (width B m) (U.2 i j * radix (2^d*B) + imm m U.1 U.2 i j)
  table : ∀ n, n ≤ B → ∀ i, i < m → ∀ k, k ≤ n → Signed (width B m) (itable B m g w n i k)
  convolution : ∀ n, n < B → ∀ i, i < m → ∀ a, a < m →
    SumFits (width B m) n (iconv (itable B m g w n) a i n)
  right : ∀ n, n < B → ∀ i, i < m → Signed (width B m) (irhs B m g (itable B m g w n) n i)
  dots : ∀ n, n < B → ∀ i, i < m →
    SumFits (width B m) m (idot B m g (igeom B m g w) (itable B m g w n) n i)
  substitution : ∀ i, i < m → SumFits (width B m) (B+1) (isubst B m (itable B m g w B i))

variable {B m i k : Nat} {g : Nat → Row} {q : Seq} {w : IVec}

theorem no_overflow (ht : Topo m g) (hw : Weights m g q) (hq : Quantized B m g q) :
    NoOverflow B m g (weightCodes B q) where
  weights := (weights_codes hq).mpr hw
  inputs := fun _ hi _ _ h => weight_fits hw hq hi h
  matrices := fun _ hd _ hi _ hj => idbl_fits ht hw hq hd hi hj
  products := fun _ hd _ hi _ hj => idbl_step_fits ht hw hq hd hi hj
  table := fun _ hn _ hi _ hk => itable_fits ht hw hq hn hi hk
  convolution := fun _ hn _ hi _ ha => iconv_fits ht hw hq hn hi ha
  right := fun _ hn _ hi => irhs_fits ht hw hq hn hi
  dots := fun _ hn _ hi => idot_fits ht hw hq hn hi
  substitution := fun _ hi => isubst_fits ht hw hq hi

theorem NoOverflow.output (h : NoOverflow B m g w) (hi : i < m) :
    Signed (width B m) (ievaluate B m g w i) := (h.substitution _ hi).total

/-- The specification uses the independent row-major computation, including its original poly. -/
structure Correct (B m : Nat) (g : Nat → Row) (q : Seq) (w : IVec) : Prop where
  bounded : NoOverflow B m g w
  coeff : ∀ i, i < m → ∀ k, k ≤ B →
    decode (k*B*m) (itable B m g w B i k) = Ratio.coeffs B m (exportRows g) q i k
  denominator : ∀ i, i < m → ∀ k, k ≤ B →
    (Ratio.coeffs B m (exportRows g) q i k).den ∣ 2^(k*B*(i+1))
  divisions : ∀ n, n < B → ∀ i, i < m →
    let z := isum m (idot B m g (igeom B m g w) (itable B m g w n) n i)
    z % radix (2^rounds m*B) = 0 ∧ z / radix (2^rounds m*B) = itable B m g w B i (n+1)
  result : ∀ i, i < m → decode (outputScale B m) (ievaluate B m g w i) =
    Ratio.poly B (Ratio.coeffs B m (exportRows g) q i)

theorem verified (ht : Topo m g) (hw : Weights m g q) (hq : Quantized B m g q) :
    Correct B m g q (weightCodes B q) where
  bounded := no_overflow ht hw hq
  coeff := fun _ hi => (integer_ratio ht hq hi).1
  denominator := fun _ hi _ hk => coeff_grid ht hq (ratio_rows ht B q) hi hk
  divisions := by
    intro n hn i hi
    rw [itable_exact ht hq (Nat.le_refl B) i hi (n+1) hn]
    exact no_truncation ht hq hn hi
  result := fun _ hi => (integer_ratio ht hq hi).2

theorem verified_codes (ht : Topo m g) (hw : ValidCodes B m g w) :
    Correct B m g (fromCodes B w) w := by
  have h := verified ht (codes_weights hw) (codes_quantized B m g w)
  rwa [codes_inverse] at h

theorem verified_stage {G : Defect.Net} (hg : Defect.Ordered G m) (h j : Nat) :
    let B := Defect.bits m h
    let q := Defect.weights G B (Defect.stage G m h j)
    Correct B m (layout G) q (weightCodes B q) ∧ width B m ≤ 2048 * Defect.D m h ^ 3 ∧
      40 * rounds m ≤ B :=
  ⟨verified (layout_topo hg) (stage_weights hg (Defect.stage_pos hg h j) _)
    (stage_quantized _ _ _ _), width_poly m h, rounds_bits m h⟩

#print axioms no_overflow
#print axioms verified
#print axioms verified_codes
#print axioms verified_stage
#print axioms integer_run
#print axioms chop_input

end CCV.Series
