import CCV.Series.MatrixWidth
import CCV.Series.RatioBridge

namespace CCV.Series

variable {m B n k i a p : Nat} {g : Nat → Row} {q : Seq} {z : IVec}

private theorem isum_abs (hz : ∀ i, i < n → (z i).natAbs ≤ 2^p) :
    (isum n z).natAbs ≤ n*2^p := by
  induction n with
  | zero => simp [isum]
  | succ n ih =>
    have h := ih (fun _ hi => hz _ (Nat.lt_succ_of_lt hi))
    have k := hz n (Nat.lt_succ_self n)
    rw [isum, Nat.succ_mul]
    omega

private theorem sum_word (hp : n+p ≤ frac B m + expo B m)
    (hz : ∀ i, i < n → (z i).natAbs ≤ 2^p) : SumFits (width B m) n z := by
  intro b
  let v := fun i => if b i then z i else 0
  have hv (i : Nat) (hi : i < n) : (v i).natAbs ≤ 2^p := by
    unfold v; split
    · exact hz i hi
    · exact Nat.zero_le _
  have h : (isum n v).natAbs < 2^(width B m-1) := by
    apply Nat.lt_of_le_of_lt (isum_abs hv)
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self))
    rw [← Nat.pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by unfold width; omega)
  change -((2^(width B m-1) : Nat) : Int) ≤ isum n v ∧ isum n v < ((2^(width B m-1) : Nat) : Int)
  omega

theorem coeff_abs (ht : Topo m g) (hw : Weights m g q) (hq : Quantized B m g q)
    (hn : n ≤ B) (hi : i < m) (hk : k ≤ n) :
    (itable B m g (weightCodes B q) n i k).natAbs ≤ 2^(k*B*m+k+1) := by
  rw [itable_exact ht hq hn i hi k hk]
  have h := ((lower_grid ht hq hi hn hk).fits (parallel_bound ht hw n i hi k hk)).2
  unfold radix at h
  omega

theorem itable_fits (ht : Topo m g) (hw : Weights m g q) (hq : Quantized B m g q)
    (hn : n ≤ B) (hi : i < m) (hk : k ≤ n) :
    Signed (width B m) (itable B m g (weightCodes B q) n i k) := by
  rw [itable_exact ht hq hn i hi k hk]
  exact (lower_grid ht hq hi hn hk).signed (col_le (Nat.le_trans hk hn) m)
    (by unfold expo; omega) (parallel_bound ht hw n i hi k hk)

theorem iconv_fits (ht : Topo m g) (hw : Weights m g q) (hq : Quantized B m g q)
    (hn : n < B) (hi : i < m) (ha : a < m) :
    SumFits (width B m) n (iconv (itable B m g (weightCodes B q) n) a i n) := by
  apply sum_word (p := (n+1)*B*m+(n+1)+2)
  · have := col_le (k := n+1) hn m
    unfold expo; omega
  intro l hl
  rw [iconv, Int.natAbs_mul]
  apply Nat.le_trans (Nat.mul_le_mul (coeff_abs ht hw hq (Nat.le_of_lt hn) ha hl)
    (coeff_abs ht hw hq (Nat.le_of_lt hn) hi (Nat.sub_le n l)))
  rw [← Nat.pow_add]
  have h : l.succ*B*m + (n-l)*B*m = (n+1)*B*m := by
    rw [← Nat.add_mul, ← Nat.add_mul, show l+1+(n-l) = n+1 by omega]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- A signed sum can be much smaller than its absolute-sum bound: use u = c - A c. -/
theorem rhs_residual (ht : Topo m g) (hw : Weights m g q) (n : Nat) (hi : i < m) :
    let u := rhs g (parallel n m g q) n i;
    -(2:Rat)^(n+2) ≤ u ∧ u ≤ 2^(n+2) := by
  let c := parallel (n+1) m g q
  let x := col c (n+1)
  have hx : ∀ j, j < m → -(2:Rat)^(n+1) ≤ x j ∧ x j ≤ 2^(n+1) :=
    fun j hj => parallel_bound ht hw (n+1) j hj (n+1) (Nat.le_refl _)
  have h1 := hx i hi
  have h2 := mv_prefix_bound (mat_norm ht hw) hx hi (Nat.le_refl m)
  rw [Rat.one_mul] at h2
  have eq : x i = rs m (fun j => mat g q i j * x j) + rhs g (parallel n m g q) n i := by
    have h := ((parallel_rows ht (n+1) q).system ht).2 n (Nat.lt_succ_self n) i hi
    rw [rhs_congr ht (c := c) (c' := parallel n m g q)
      (fun j _ => parallel_prefix g q (Nat.le_succ n) j) hi] at h
    exact h
  dsimp only
  rw [Rat.pow_succ (n := n+1)]
  grind

theorem irhs_fits (ht : Topo m g) (hw : Weights m g q) (hq : Quantized B m g q)
    (hn : n < B) (hi : i < m) :
    Signed (width B m) (irhs B m g (itable B m g (weightCodes B q) n) n i) := by
  rw [irhs_exact ht hq hn (itable_exact ht hq (Nat.le_of_lt hn)) hi]
  exact (rhs_grid ht hq hn hi).signed (e := n+2) (col_le hn m) (by unfold expo; omega)
    (rhs_residual ht hw n hi)

theorem idot_fits (ht : Topo m g) (hw : Weights m g q) (hq : Quantized B m g q)
    (hn : n < B) (hi : i < m) :
    let w := weightCodes B q
    SumFits (width B m) m (idot B m g (igeom B m g w) (itable B m g w n) n i) := by
  apply sum_fits_of_bound (f := dot m g q n i) (e := rounds m+(n+2))
    (temp_le hn (Nat.zero_lt_of_lt hi)) (by unfold expo; omega)
  · exact fun _ hj => dot_term_grid ht hq hn hi hj
  · exact fun _ hj => idot_exact ht hq hn (itable_exact ht hq (Nat.le_of_lt hn)) hi hj
  · rw [two_add]
    exact mv_abs_sum_bound (x := rhs g (parallel n m g q) n) (dbl_norm ht hw (rounds m)).2
      (fun _ hj => rhs_residual ht hw n hj) hi

theorem isubst_fits (ht : Topo m g) (hw : Weights m g q) (hq : Quantized B m g q)
    (hi : i < m) :
    SumFits (width B m) (B+1) (isubst B m (itable B m g (weightCodes B q) B i)) := by
  apply sum_word (p := outputScale B m+1)
  · have := output_le B (Nat.zero_lt_of_lt hi)
    unfold expo; omega
  intro k hk
  have h := Nat.le_of_lt_succ hk
  rw [isubst, Int.natAbs_mul, radix, Int.natAbs_natCast]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (coeff_abs ht hw hq (Nat.le_refl B) hi h))
  rw [← Nat.pow_add]
  have := subst_scale_le m h
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms itable_fits
#print axioms iconv_fits
#print axioms rhs_residual
#print axioms irhs_fits
#print axioms idot_fits
#print axioms isubst_fits

end CCV.Series
