import CCV.Series.Base

namespace CCV.Series

def rowAbs (x : Rat) : Rat := if 0 ≤ x then x else -x

def rowL1 (m : Nat) (x : Seq) : Rat := rs m (fun j => rowAbs (x j))

def RowBound (m : Nat) (A : Mat) (M : Rat) : Prop :=
  ∀ i, i < m → rowL1 m (A i) ≤ M

variable {m n i j k : Nat} {M N : Rat} {A B : Mat} {x : Seq} {g : Nat → Row} {q : Seq}

theorem rowAbs_le {a : Rat} : rowAbs a ≤ M ↔ -M ≤ a ∧ a ≤ M := by
  unfold rowAbs
  split <;> grind

private theorem rowAbs_nonneg (a : Rat) : 0 ≤ rowAbs a := by
  unfold rowAbs
  split <;> grind

private theorem rowAbs_eq {a : Rat} (ha : 0 ≤ a) : rowAbs a = a := ite_eq_left ha

private theorem rowAbs_neg (a : Rat) : rowAbs (-a) = rowAbs a := by
  unfold rowAbs
  grind

private theorem rowAbs_add (a b : Rat) : rowAbs (a+b) ≤ rowAbs a + rowAbs b := by
  have ha : -rowAbs a ≤ a ∧ a ≤ rowAbs a := rowAbs_le.mp Rat.le_refl
  have hb : -rowAbs b ≤ b ∧ b ≤ rowAbs b := rowAbs_le.mp Rat.le_refl
  apply rowAbs_le.mpr
  grind

private theorem rowAbs_mul (a b : Rat) : rowAbs (a*b) = rowAbs a * rowAbs b := by
  have h := Rat.mul_nonneg (rowAbs_nonneg a) (rowAbs_nonneg b)
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;>
    simp only [rowAbs, ha, hb, ite_true, ite_false] at h ⊢ <;> grind

private theorem add_le {a b c d : Rat} (h : a ≤ b) (k : c ≤ d) : a+c ≤ b+d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h) (Rat.add_le_add_left.mpr k)

private theorem sum_le {f u : Seq} (h : ∀ i, i < n → f i ≤ u i) : rs n f ≤ rs n u := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    rw [rs_succ, rs_succ]
    exact add_le (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))

private theorem rowL1_succ (n : Nat) (f : Seq) :
    rowL1 (n+1) f = rowL1 n f + rowAbs (f n) := rfl

private theorem rowL1_nonneg (n : Nat) (f : Seq) : 0 ≤ rowL1 n f :=
  rs_nonneg fun _ _ => rowAbs_nonneg _

private theorem rowL1_zero (n : Nat) : rowL1 n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rowL1_succ, ih, rowAbs_eq Rat.le_refl, Rat.add_zero]

private theorem rowL1_add (n : Nat) (f u : Seq) :
    rowL1 n (fun j => f j + u j) ≤ rowL1 n f + rowL1 n u := by
  unfold rowL1
  rw [← rs_add]
  exact sum_le fun _ _ => rowAbs_add _ _

private theorem rowL1_scale (n : Nat) (a : Rat) (f : Seq) :
    rowL1 n (fun j => a * f j) = rowAbs a * rowL1 n f := by
  simp only [rowL1, rowAbs_mul, rs_mul]

theorem rowL1_mono (f : Seq) (hn : n ≤ m) : rowL1 n f ≤ rowL1 m f := by
  induction hn with
  | refl => exact Rat.le_refl
  | @step m _ ih =>
    rw [rowL1_succ]
    have := rowAbs_nonneg (f m)
    grind

theorem rowL1_term (h : rowL1 m x ≤ M) (hk : k < m) : -M ≤ x k ∧ x k ≤ M := by
  have hs := Rat.le_trans (rowL1_mono x hk) h
  rw [rowL1_succ] at hs
  have := rowL1_nonneg k x
  apply rowAbs_le.mp
  grind

private theorem rowAbs_sum (n : Nat) (f : Seq) : rowAbs (rs n f) ≤ rowL1 n f := by
  induction n with
  | zero => rw [rs_zero, rowAbs_eq Rat.le_refl]; exact Rat.le_refl
  | succ n ih =>
    rw [rs_succ, rowL1_succ]
    exact Rat.le_trans (rowAbs_add _ _) (Rat.add_le_add_right.mpr ih)

theorem rowL1_prefix (h : rowL1 m x ≤ M) (hn : n ≤ m) : -M ≤ rs n x ∧ rs n x ≤ M :=
  rowAbs_le.mp (Rat.le_trans (rowAbs_sum n x) (Rat.le_trans (rowL1_mono x hn) h))

theorem RowBound.entry (hA : RowBound m A M) (hi : i < m) (hj : j < m) :
    -M ≤ A i j ∧ A i j ≤ M := rowL1_term (hA i hi) hj

theorem RowBound.ma (hA : RowBound m A M) (hB : RowBound m B N) :
    RowBound m (ma A B) (M+N) := fun i hi =>
  Rat.le_trans (rowL1_add m (A i) (B i)) (add_le (hA i hi) (hB i hi))

-- Each new inner index adds one scaled row, even before the product is complete.
private theorem rowL1_mm (hB : RowBound m B N) (f : Seq) (hn : n ≤ m) :
    rowL1 m (fun j => rs n (fun k => f k * B k j)) ≤ rowL1 n f * N := by
  induction n with
  | zero =>
    simp only [rs_zero, rowL1_zero, show rowL1 0 f = 0 from rfl, Rat.zero_mul]
    exact Rat.le_refl
  | succ n ih =>
    simp only [rs_succ, rowL1_succ n f, Rat.add_mul]
    refine Rat.le_trans (rowL1_add m (fun j => rs n (fun k => f k * B k j))
      (fun j => f n * B n j)) ?_
    rw [rowL1_scale]
    exact add_le (ih (Nat.le_of_succ_le hn))
      (Rat.mul_le_mul_of_nonneg_left (hB n hn) (rowAbs_nonneg _))

theorem RowBound.mm_prefix (hA : RowBound m A M) (hB : RowBound m B N) (hn : n ≤ m) :
    RowBound m (mm n A B) (M*N) := by
  intro i hi
  have hN := Rat.le_trans (rowL1_nonneg m (B i)) (hB i hi)
  exact Rat.le_trans (rowL1_mm hB (A i) hn)
    (Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (rowL1_mono (A i) hn) (hA i hi)) hN)

theorem RowBound.mm (hA : RowBound m A M) (hB : RowBound m B N) :
    RowBound m (mm m A B) (M*N) := hA.mm_prefix hB (Nat.le_refl m)

theorem mv_abs_sum_bound (hA : RowBound m A M) (hx : ∀ j, j < m → -N ≤ x j ∧ x j ≤ N)
    (hi : i < m) : rowL1 m (fun j => A i j * x j) ≤ M*N := by
  have hN := Rat.le_trans (rowAbs_nonneg (x i)) (rowAbs_le.mpr (hx i hi))
  refine Rat.le_trans ?_ (Rat.mul_le_mul_of_nonneg_right (hA i hi) hN)
  rw [Rat.mul_comm _ N]
  unfold rowL1
  rw [← rs_mul]
  apply sum_le
  intro j hj
  rw [rowAbs_mul, Rat.mul_comm]
  exact Rat.mul_le_mul_of_nonneg_right (rowAbs_le.mpr (hx j hj)) (rowAbs_nonneg _)

theorem mv_term_bound (hA : RowBound m A M) (hx : ∀ j, j < m → -N ≤ x j ∧ x j ≤ N)
    (hi : i < m) (hk : k < m) : -(M*N) ≤ A i k * x k ∧ A i k * x k ≤ M*N :=
  rowL1_term (mv_abs_sum_bound hA hx hi) hk

theorem mv_prefix_bound (hA : RowBound m A M) (hx : ∀ j, j < m → -N ≤ x j ∧ x j ≤ N)
    (hi : i < m) (hn : n ≤ m) :
    -(M*N) ≤ rs n (fun k => A i k * x k) ∧ rs n (fun k => A i k * x k) ≤ M*N :=
  rowL1_prefix (mv_abs_sum_bound hA hx hi) hn

theorem mm_abs_sum_bound (hA : RowBound m A M) (hB : RowBound m B N)
    (hi : i < m) (hj : j < m) : rowL1 m (fun k => A i k * B k j) ≤ M*N :=
  mv_abs_sum_bound (x := fun k => B k j) hA (fun _ hk => hB.entry hk hj) hi

theorem mm_term_bound (hA : RowBound m A M) (hB : RowBound m B N)
    (hi : i < m) (hj : j < m) (hk : k < m) : -(M*N) ≤ A i k * B k j ∧ A i k * B k j ≤ M*N :=
  rowL1_term (mm_abs_sum_bound hA hB hi hj) hk

theorem mm_prefix_bound (hA : RowBound m A M) (hB : RowBound m B N)
    (hi : i < m) (hj : j < m) (hn : n ≤ m) :
    -(M*N) ≤ rs n (fun k => A i k * B k j) ∧ rs n (fun k => A i k * B k j) ≤ M*N :=
  (hA.mm_prefix hB hn).entry hi hj

private theorem rowL1_eye (m i : Nat) : rowL1 m (eye i) = if i < m then 1 else 0 := by
  induction m with
  | zero => rw [ite_eq_right (Nat.not_lt_zero i)]; rfl
  | succ m ih =>
    rw [rowL1_succ, ih]
    unfold eye
    have h0 : rowAbs 0 = 0 := rowAbs_eq Rat.le_refl
    have h1 : rowAbs 1 = 1 := rowAbs_eq (by decide)
    grind

theorem eye_norm (m : Nat) : RowBound m eye 1 := by
  intro i hi
  rw [rowL1_eye, ite_eq_left hi]
  exact Rat.le_refl

theorem mat_norm (ht : Topo m g) (hw : Weights m g q) : RowBound m (mat g q) 1 := by
  intro i hi
  have he := ht i hi
  unfold mat
  cases e : g i with
  | plus | minus => rw [rowL1_zero]; decide
  | inv a =>
    rw [e] at he
    change rowL1 m (fun j => -eye a j) ≤ 1
    simpa only [rowL1, rowAbs_neg] using eye_norm m a (Nat.lt_trans he hi)
  | avg a b =>
    rw [e] at he
    obtain ⟨h0, h1⟩ := hw i hi a b e
    refine Rat.le_trans (rowL1_add m (fun j => q i * eye a j)
      (fun j => (1-q i) * eye b j)) ?_
    rw [rowL1_scale, rowL1_scale, rowL1_eye, rowL1_eye, ite_eq_left (Nat.lt_trans he.1 hi),
      ite_eq_left (Nat.lt_trans he.2 hi), rowAbs_eq h0, rowAbs_eq ((Rat.le_iff_sub_nonneg _ _).mp h1)]
    grind

theorem dbl_norm (ht : Topo m g) (hw : Weights m g q) (d : Nat) :
    RowBound m (dbl m (mat g q) d).1 1 ∧ RowBound m (dbl m (mat g q) d).2 ((2:Rat)^d) := by
  induction d with
  | zero => rw [Rat.pow_zero]; exact ⟨mat_norm ht hw, eye_norm m⟩
  | succ d ih =>
    have hP := ih.1.mm ih.1
    have hS := ih.2.ma (ih.1.mm ih.2)
    rw [Rat.one_mul] at hP hS
    rw [Rat.pow_succ, show (2:Rat)^d * 2 = 2^d + 2^d by grind]
    exact ⟨hP, hS⟩

#print axioms RowBound.mm_prefix
#print axioms mv_abs_sum_bound
#print axioms mv_term_bound
#print axioms mv_prefix_bound
#print axioms mm_abs_sum_bound
#print axioms mm_term_bound
#print axioms mm_prefix_bound
#print axioms mat_norm
#print axioms dbl_norm

end CCV.Series
