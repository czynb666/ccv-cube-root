import CCV.MixedSeries.Linear

namespace CCV.MixedSeries
open Series

variable {m n i j k t r : Nat} {F : System Int} {x : IVec} {y : Seq}

theorem Ordered.directed_support (h : Ordered m n F) (hi : i < n) (hj : j < n) (hk : k < n)
    (nz : directed m F i j k ≠ 0) :
    level m k ≤ level m j ∧ level m j + level m k = level m i := by
  by_cases lt : level m k < level m j
  · refine ⟨Nat.le_of_lt lt, ?_⟩
    by_cases hz : F.Q i j k = 0
    · have h' : F.Q i k j ≠ 0 := by
        intro e
        simp [directed, hz, e] at nz
      rw [Nat.add_comm, h.quad _ hi _ hk _ hj h']
    · exact h.quad _ hi _ hj _ hk hz
  · rw [directed, ite_eq_right lt, Int.add_zero] at nz
    split at nz
    · exact ⟨‹_›,h.quad _ hi _ hj _ hk nz⟩
    · exact False.elim (nz rfl)

theorem Ordered.tri (h : Ordered m n F) (x : IVec) : Tri n (asMat (matrix m n F x)) := by
  intro i hi j hj hij
  have z : F.A i j = 0 := by
    apply Classical.byContradiction; intro nz
    exact Nat.not_lt_of_le hij (h.linear _ hi _ hj nz)
  have zq (k : Nat) (hk : k < n) : directed m F i j k = 0 := by
    apply Classical.byContradiction; intro nz
    have hl := (h.directed_support hi hj hk nz).2
    have hm := level_mono (m := m) hij
    have hp : 0 < level m k := Nat.succ_pos _
    omega
  change ((F.A i j + isum n (fun k => directed m F i j k * x k) : Int) : Rat) = 0
  rw [z, Int.zero_add, cast_sum]
  apply rs_zero_of
  intro k hk
  rw [asRat, zq k hk, Int.zero_mul, Rat.intCast_zero]

private theorem regroup (m n : Nat) (F : System Int) (y : Seq) (i : Nat) :
    rs n (fun j => rs n fun k => (directed m F i j k : Rat) * y k * y j) =
      bil n (liftInt F) y y i := by
  let term := fun j k => (F.Q i j k : Rat) * (y j * y k)
  let a := fun j k => if level m k ≤ level m j then term j k else 0
  let b := fun j k => if level m j < level m k then term j k else 0
  have pair (j k : Nat) : (directed m F i j k : Rat) * y k * y j = a j k + b k j := by
    simp only [directed, Rat.intCast_add, a, b, term]
    split <;> split <;> grind
  have combine (j k : Nat) : a j k + b j k = term j k := by
    unfold a b
    split <;> split <;> first | omega | rw [Rat.zero_add] | rw [Rat.add_zero]
  calc
    _ = rs n (fun j => rs n fun k => a j k + b k j) :=
      rs_congr (fun j _ => rs_congr (fun k _ => pair j k))
    _ = rs n (fun j => rs n (a j)) + rs n (fun j => rs n (b j)) := by
      simp only [rs_add]
      rw [rs_switch n n b]
    _ = rs n (fun j => rs n (term j)) := by
      rw [← rs_add]
      apply rs_congr; intro j _
      rw [← rs_add]
      exact rs_congr fun k _ => combine j k
    _ = _ := rfl

/-- Only the lower-order leg of each product is read from x. At equal
    orders the ordered terms are not symmetrized. -/
theorem action (h : Ordered m n F) (hxy : ∀ k, k < n → level m k < t → asRat x k = y k)
    (hi : i < n) (hl : level m i < 2*t) :
    mv n (asMat (matrix m n F x)) y i =
      mv n (liftInt F).A y i + bil n (liftInt F) y y i := by
  rw [← regroup m, mv, mv, ← rs_add]
  apply rs_congr; intro j hj
  change ((F.A i j + isum n (fun k => directed m F i j k * x k) : Int) : Rat) * y j =
    (F.A i j : Rat) * y j + _
  rw [Rat.intCast_add, Rat.add_mul, cast_sum, rs_right]
  apply congrArg ((F.A i j : Rat) * y j + ·)
  apply rs_congr; intro k hk
  change ((directed m F i j k * x k : Int) : Rat) * y j = _
  rw [Rat.intCast_mul]
  by_cases hz : directed m F i j k = 0
  · simp only [hz, Rat.intCast_zero, Rat.zero_mul]
  · obtain ⟨hn,he⟩ := h.directed_support hi hj hk hz
    have hx : (x k : Rat) = y k := hxy k hk (by omega)
    rw [hx]

theorem double_prefix (h : Ordered m n F) (hy : Solution n (liftInt F) y)
    (hxy : ∀ k, k < n → level m k < t → asRat x k = y k)
    (hi : i < n) (hl : level m i < 2*t) : asRat (step m n F x) i = y i := by
  apply linear_prefix (h.tri x) _ hi hl
  intro j hj hlt
  rw [action h hxy hj hlt, Rat.add_comm (_ + _), ← Rat.add_assoc]
  exact hy j hj

theorem iterate_eq (h : Ordered m n F) (hy : Solution n (liftInt F) y) (r : Nat)
    (hi : i < n) : asRat (iterate m n F r) i = if level m i < 2^r then y i else 0 := by
  induction r generalizing i with
  | zero =>
    have hp : 1 ≤ level m i := Nat.succ_pos _
    rw [Nat.pow_zero, ite_eq_right (Nat.not_lt_of_le hp)]
    exact Rat.intCast_zero
  | succ r ih =>
    by_cases ha : level m i < 2^(r+1)
    · simp only [asRat, iterate, ha, ite_true]
      rw [Nat.pow_succ, Nat.mul_comm] at ha
      exact double_prefix (x := iterate m n F r) h hy
        (fun k hk hl => (ih hk).trans (ite_eq_left hl)) hi ha
    · simp only [asRat, iterate, ha, ite_false, Rat.intCast_zero]

theorem solve_eq (h : Ordered m n F) (hy : Solution n (liftInt F) y) (hi : i < n) :
    (solve m n F i : Rat) = y i := by
  have hl := Nat.div_le_self i m
  have hc := rounds_cover (n+1)
  exact (iterate_eq h hy (rounds (n+1)) hi).trans (ite_eq_left (by unfold level; omega))

#print axioms Ordered.tri
#print axioms action
#print axioms double_prefix
#print axioms iterate_eq
#print axioms solve_eq

end CCV.MixedSeries
