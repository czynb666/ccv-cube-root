import CCV.Series.Exact

namespace CCV.Series

variable {B m n d p r i j k l : Nat} {A D : Mat} {g : Nat → Row} {q : Seq}

def MatGrid (m p : Nat) (A : Mat) : Prop := ∀ i, i < m → ∀ j, j < m → Grid p (A i j)

theorem MatGrid.mono (h : MatGrid m p A) (hp : p ≤ r) : MatGrid m r A :=
  fun _ hi _ hj => (h _ hi _ hj).mono hp

theorem MatGrid.ma (ha : MatGrid m p A) (hb : MatGrid m p D) : MatGrid m p (ma A D) :=
  fun _ hi _ hj => (ha _ hi _ hj).add (hb _ hi _ hj)

theorem MatGrid.mm_prefix (ha : MatGrid m p A) (hb : MatGrid m r D) (hn : n ≤ m) :
    MatGrid m (p+r) (mm n A D) := by
  intro i hi j hj
  apply grid_rs
  intro k hk
  have h := Nat.lt_of_lt_of_le hk hn
  exact (ha i hi k h).mul (hb k h j hj)

private theorem grid_eye (p i j : Nat) : Grid p (eye i j) := by
  unfold eye
  split
  · exact grid_one _
  · exact grid_zero _

theorem mat_grid (hq : Quantized B m g q) : MatGrid m B (mat g q) := by
  intro i hi j _
  unfold mat
  cases e : g i with
  | plus | minus => exact grid_zero _
  | inv a => exact (grid_eye _ _ _).neg
  | avg a b =>
    have w := hq i hi a b e
    exact (w.mul (grid_eye 0 a j)).add (((grid_one _).sub w).mul (grid_eye 0 b j))

theorem dbl_grid (hq : Quantized B m g q) (d : Nat) :
    MatGrid m (2^d*B) (dbl m (mat g q) d).1 ∧ MatGrid m (2^d*B) (dbl m (mat g q) d).2 := by
  induction d with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul]
    exact ⟨mat_grid hq, fun _ _ _ _ => grid_eye _ _ _⟩
  | succ d ih =>
    rw [Nat.pow_succ, Nat.mul_two, Nat.add_mul]
    exact ⟨ih.1.mm_prefix ih.1 (Nat.le_refl _),
      (ih.2.mono (Nat.le_add_right _ _)).ma (ih.1.mm_prefix ih.2 (Nat.le_refl _))⟩

theorem geom_grid (hq : Quantized B m g q) : MatGrid m (2^rounds m*B) (geom m g q) :=
  (dbl_grid hq _).2

theorem block_budget (hd : d ≤ rounds m) (hm : 0 < m) (B : Nat) : 2^d*B ≤ 2*B*m := by
  rw [Nat.mul_right_comm 2 B m]
  exact Nat.mul_le_mul_right B (Nat.le_trans (Nat.pow_le_pow_right (by decide) hd)
    (Nat.le_of_lt (rounds_upper hm)))

theorem column_grid (ht : Topo m g) (hq : Quantized B m g q) (hi : i < m) (hk : k ≤ B) :
    Grid (k*B*m) (parallel B m g q i k) :=
  (coeff_grid ht hq (parallel_rows ht B q) hi hk).mono (Nat.mul_le_mul_left _ hi)

theorem lower_grid (ht : Topo m g) (hq : Quantized B m g q) (hi : i < m)
    (hn : n ≤ B) (hk : k ≤ n) : Grid (k*B*m) (parallel n m g q i k) := by
  rw [← parallel_prefix (m := m) g q hn i k hk]
  exact column_grid ht hq hi (Nat.le_trans hk hn)

def convTerms (c : Mat) (a i n : Nat) : Seq := fun l => c a (l+1) * c i (n-l)

theorem conv_term_grid (ht : Topo m g) (hq : Quantized B m g q) (hi : i < m) {a : Nat}
    (ha : a < m) (hn : n < B) (hl : l < n) :
    Grid ((n+1)*B*m) (convTerms (parallel n m g q) a i n l) := by
  have h := (lower_grid ht hq ha (Nat.le_of_lt hn) hl).mul
    (lower_grid ht hq hi (Nat.le_of_lt hn) (Nat.sub_le n l))
  rw [← Nat.add_mul, ← Nat.add_mul, show l+1+(n-l) = n+1 by omega] at h
  exact h

theorem conv_prefix_grid (ht : Topo m g) (hq : Quantized B m g q) (hi : i < m) {a : Nat}
    (ha : a < m) (hn : n < B) (hl : l ≤ n) :
    Grid ((n+1)*B*m) (rs l (convTerms (parallel n m g q) a i n)) :=
  grid_rs fun _ hk => conv_term_grid ht hq hi ha hn (Nat.lt_of_lt_of_le hk hl)

theorem grid_pow {x : Rat} (h : Grid p x) (k : Nat) : Grid (k*p) (x^k) := by
  induction k with
  | zero => rw [Rat.pow_zero]; exact grid_one _
  | succ k ih => rw [Rat.pow_succ, Nat.succ_mul]; exact ih.mul h

theorem rhs_grid (ht : Topo m g) (hq : Quantized B m g q) (hn : n < B) (hi : i < m) :
    Grid ((n+1)*B*m) (rhs g (parallel n m g q) n i) := by
  have h := ht i hi
  unfold rhs
  cases e : g i with
  | plus =>
    simp only [pos]
    split
    · exact grid_one _
    · exact grid_zero _
  | minus =>
    have he := grid_pow (grid_one 0).neg (n+1)
    rw [Nat.mul_zero] at he
    exact he.mono (Nat.zero_le _)
  | inv a =>
    rw [e, Row.earlier] at h
    exact (conv_prefix_grid ht hq hi (Nat.lt_trans h hi) hn (Nat.le_refl n)).neg
  | avg a b => exact grid_zero _

/-- Natural scale of S times a column of order k, before exact rescaling. -/
def temp (B m k : Nat) : Nat := 2^rounds m*B + k*B*m

theorem temp_budget (hm : 0 < m) (B k : Nat) : temp B m k ≤ (k+3)*B*m := by
  unfold temp
  rw [Nat.add_mul k, Nat.add_mul _ (3*B)]
  have h1 := block_budget (Nat.le_refl (rounds m)) hm B
  have h2 : 2*B*m ≤ 3*B*m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  omega

def dot (m : Nat) (g : Nat → Row) (q : Seq) (n i : Nat) : Seq :=
  fun j => geom m g q i j * rhs g (parallel n m g q) n j

theorem dot_term_grid (ht : Topo m g) (hq : Quantized B m g q) (hn : n < B)
    (hi : i < m) (hj : j < m) : Grid (temp B m (n+1)) (dot m g q n i j) :=
  (geom_grid hq i hi j hj).mul (rhs_grid ht hq hn hj)

theorem dot_prefix_grid (ht : Topo m g) (hq : Quantized B m g q) (hn : n < B)
    (hi : i < m) (hl : l ≤ m) : Grid (temp B m (n+1)) (rs l (dot m g q n i)) :=
  grid_rs fun _ hj => dot_term_grid ht hq hn hi (Nat.lt_of_lt_of_le hj hl)

def substTerms (x : Seq) : Seq := fun k => (1/8:Rat)^k * x k

theorem subst_term_grid (ht : Topo m g) (hq : Quantized B m g q) (hi : i < m) (hk : k ≤ B) :
    Grid (k*3 + k*B*m) (substTerms (parallel B m g q i) k) := by
  have h : Grid 3 (1/8:Rat) := by unfold Grid; decide +kernel
  exact (grid_pow h k).mul (column_grid ht hq hi hk)

theorem subst_prefix_grid (ht : Topo m g) (hq : Quantized B m g q) (hi : i < m)
    (hl : l ≤ B+1) : Grid (B*3 + B*B*m) (rs l (substTerms (parallel B m g q i))) := by
  apply grid_rs
  intro k hk
  have h : k ≤ B := by omega
  exact (subst_term_grid ht hq hi h).mono (Nat.add_le_add (Nat.mul_le_mul_right _ h)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)))

theorem evaluate_grid (ht : Topo m g) (hq : Quantized B m g q) (hi : i < m) :
    Grid (B*3 + B*B*m) (evaluate B m g q i) :=
  subst_prefix_grid ht hq hi (Nat.le_refl _)

#print axioms dbl_grid
#print axioms conv_prefix_grid
#print axioms rhs_grid
#print axioms temp_budget
#print axioms dot_prefix_grid
#print axioms evaluate_grid

end CCV.Series
