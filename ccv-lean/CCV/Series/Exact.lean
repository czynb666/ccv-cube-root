import CCV.Series.Table
import CCV.Series.Doubling
import CCV.Series.Grid

namespace CCV.Series

variable {B K m i n k : Nat} {g : Nat → Row} {q : Seq} {c : Mat}

theorem geom_solves (ht : Topo m g) (q : Seq) : Solves m (mat g q) (geom m g q) :=
  fun _ _ h _ hi => dbl_solve (mat_tri ht q) (rounds_cover m) h hi

/-- The dense computation satisfies all four finite row equations. -/
theorem parallel_rows (ht : Topo m g) (B : Nat) (q : Seq) :
    Rows B m g q (parallel B m g q) := fill_rows ht (geom_solves ht q) B

/-- Coefficients agree on the whole requested prefix, for arbitrary rational weights. -/
theorem parallel_agree (ht : Topo m g) (hc : Rows B m g q c) (hi : i < m) :
    Agree B (parallel B m g q i) (c i) := fill_agree ht (geom_solves ht q) hc hi

theorem parallel_prefix (g : Nat → Row) (q : Seq) (h : K ≤ B) (i : Nat) :
    Agree K (parallel B m g q i) (parallel K m g q i) := fill_keep _ _ _ h i

theorem evaluate_eq (ht : Topo m g) (hc : Rows B m g q c) (hi : i < m) :
    evaluate B m g q i = poly B (c i) := poly_agree (parallel_agree ht hc hi)

theorem evaluate_column (ht : Topo m g) (hc : Rows B m g q c) (hn : n < B) (hi : i < m) :
    mv m (geom m g q) (rhs g c n) i = c i (n+1) :=
  geom_solves ht q _ _ ((hc.system ht).2 n hn) i hi

theorem parallel_den (ht : Topo m g) (hq : Quantized B m g q) (hi : i < m) (hk : k ≤ B) :
    (parallel B m g q i k).den ∣ 2^(k*B*(i+1)) :=
  coeff_grid ht hq (parallel_rows ht B q) hi hk

/-- At step n+1 the matrix product is already on the target grid, without rounding. -/
theorem product_grid (ht : Topo m g) (hq : Quantized B m g q) (hn : n < B) (hi : i < m) :
    Grid ((n+1)*B*m) (mv m (geom m g q) (rhs g (parallel n m g q) n) i) := by
  have h (j : Nat) (hj : j < m) := rhs_congr ht
    (fun l _ => parallel_prefix (m := m) g q (Nat.le_of_lt hn) l) hj
  rw [← mv_agree (geom m g q) h, evaluate_column ht (parallel_rows ht B q) hn hi]
  exact (coeff_grid ht hq (parallel_rows ht B q) hi hn).mono (Nat.mul_le_mul_left _ hi)

#print axioms parallel_rows
#print axioms parallel_agree
#print axioms evaluate_eq
#print axioms evaluate_column
#print axioms parallel_den
#print axioms product_grid

end CCV.Series
