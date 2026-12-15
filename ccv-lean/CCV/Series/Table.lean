import CCV.Series.Dense

namespace CCV.Series

variable {B m n i k : Nat} {g : Nat → Row} {q u x y : Seq} {A S c : Mat}

theorem mv_agree (A : Mat) (h : ∀ j, j < m → x j = y j) (i : Nat) :
    mv m A x i = mv m A y i := by
  apply rs_congr
  intro j hj
  rw [h j hj]

private theorem depends_below (ht : Tri m A) (hi : i < m) (h : ∀ j, j < i → x j = y j) :
    mv m A x i = mv m A y i := by
  apply rs_congr
  intro j hj
  by_cases hs : j < i
  · rw [h j hs]
  · rw [ht i hi j hj (Nat.le_of_not_lt hs), Rat.zero_mul, Rat.zero_mul]

/-- A finite existence argument, independent of powers and geometric sums. -/
theorem tri_solution (ht : Tri m A) (u : Seq) :
    ∃ x : Seq, ∀ i, i < m → x i = mv m A x i + u i := by
  suffices ∀ p, p ≤ m → ∃ x : Seq, ∀ i, i < p → x i = mv m A x i + u i from
    this m (Nat.le_refl _)
  intro p hp
  induction p with
  | zero => exact ⟨fun _ => 0, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ p ih =>
    obtain ⟨x, hx⟩ := ih (by omega)
    let z : Seq := fun j => if j = p then mv m A x p + u p else x j
    refine ⟨z, ?_⟩
    intro i hi
    have e : mv m A z i = mv m A x i := by
      apply depends_below ht (by omega)
      intro j hj
      exact ite_eq_right (by omega)
    rw [e]
    by_cases he : i = p
    · subst i; exact ite_eq_left rfl
    · exact (ite_eq_right he).trans (hx i (by omega))

/-- A left solver sends the residual right-hand side of any solution to that solution. -/
def Solves (m : Nat) (A S : Mat) : Prop := ∀ x u : Seq,
  (∀ i, i < m → x i = mv m A x i + u i) → ∀ i, i < m → mv m S u i = x i

theorem Solves.fixed (hs : Solves m A S) (ht : Tri m A) (u : Seq) (hi : i < m) :
    mv m S u i = mv m A (mv m S u) i + u i := by
  obtain ⟨x, hx⟩ := tri_solution ht u
  rw [mv_agree A (hs x u hx) i, hs x u hx i hi, hx i hi]

/-- The same S is shared by all orders. Each step computes a whole new column. -/
def fill (m : Nat) (g : Nat → Row) (S : Mat) : Nat → Mat
  | 0 => fun _ k => if k = 0 then 1 else 0
  | n+1 =>
    let old := fill m g S n
    let new := mv m S (rhs g old n)
    fun i k => if k = n+1 then new i else old i k

theorem fill_keep (S : Mat) (g : Nat → Row) (m : Nat) (hn : n ≤ B) (i : Nat) :
    Agree n (fill m g S B i) (fill m g S n i) := by
  intro k hk
  induction hn with
  | refl => rfl
  | @step b hb ih =>
    have hne : k ≠ b+1 := Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_trans hk hb))
    simp only [fill, ite_eq_right hne]
    exact ih

theorem fill_column (ht : Topo m g) (S : Mat) (hn : n < B) (i : Nat) :
    col (fill m g S B) (n+1) i = mv m S (rhs g (fill m g S B) n) i := by
  have h := fill_keep S g m hn i (n+1) (Nat.le_refl _)
  rw [col, h]
  simp only [fill, ite_true]
  symm
  exact mv_agree S (fun _ hj => rhs_congr ht
    (fun j _ => fill_keep S g m (Nat.le_of_lt hn) j) hj) i

theorem fill_rows (ht : Topo m g) (hs : Solves m (mat g q) S) (B : Nat) :
    Rows B m g q (fill m g S B) := by
  apply System.rows _ ht
  constructor
  · intro i _
    exact fill_keep S g m (Nat.zero_le B) i 0 (Nat.le_refl _)
  intro n hn i hi
  rw [mv_agree (mat g q) (fun j _ => fill_column ht S hn j), fill_column ht S hn]
  exact hs.fixed (mat_tri ht q) _ hi

theorem fill_agree (ht : Topo m g) (hs : Solves m (mat g q) S) (hc : Rows B m g q c)
    (hi : i < m) : Agree B (fill m g S B i) (c i) := by
  have h := hc.system ht
  intro k hk
  induction k using Nat.strongRecOn generalizing i with
  | ind k ih =>
    cases k with
    | zero =>
      rw [h.1 i hi]
      exact fill_keep S g m (Nat.zero_le B) i 0 (Nat.le_refl _)
    | succ n =>
      have eq : ∀ j, j < m → Agree n (fill m g S B j) (c j) := by
        intro j hj l hl
        exact ih l (by omega) hj (by omega)
      have e := mv_agree S (fun _ hj => rhs_congr ht eq hj) i
      exact (fill_column ht S hk i).trans (e.trans (hs _ _ (h.2 n hk) i hi))

def geom (m : Nat) (g : Nat → Row) (q : Seq) : Mat := (dbl m (mat g q) (rounds m)).2

def parallel (B m : Nat) (g : Nat → Row) (q : Seq) : Mat := fill m g (geom m g q) B

def evaluate (B m : Nat) (g : Nat → Row) (q : Seq) : Seq :=
  fun i => poly B (parallel B m g q i)

theorem poly_agree (h : Agree B x y) : poly B x = poly B y := by
  apply rs_congr
  intro k hk
  rw [h k (Nat.le_of_lt_succ hk)]

#print axioms tri_solution
#print axioms fill_column
#print axioms fill_rows
#print axioms fill_agree

end CCV.Series
