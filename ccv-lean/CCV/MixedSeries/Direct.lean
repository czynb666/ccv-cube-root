import CCV.MixedSeries.Double

namespace CCV.MixedSeries
open Series

variable {m n i j k : Nat} {F : System Int}

theorem Ordered.parents (h : Ordered m n F) (hi : i < n) (hj : j < n) (hk : k < n)
    (nz : F.Q i j k ≠ 0) : j < i ∧ k < i := by
  have he := h.quad i hi j hj k hk nz
  have h1 : 0 < level m j := Nat.succ_pos _
  have h2 : 0 < level m k := Nat.succ_pos _
  exact ⟨level_lt (m := m) (by omega),level_lt (m := m) (by omega)⟩

def evalRow (n : Nat) (F : System Int) (x : IVec) (i : Nat) : Int :=
  F.u i + isum n (fun j => F.A i j * x j) +
    isum n (fun j => isum n (fun k => F.Q i j k * (x j * x k)))

/-- A sequential specification, never invoked by the doubling solver. -/
def direct (n : Nat) (F : System Int) (i : Nat) : Int :=
  evalRow n F (fun j => if _h : j < i then direct n F j else 0) i
termination_by i

private theorem addEq {α : Type} [Add α] {a b c d : α} (ha : a = c) (hb : b = d) :
    a + b = c + d := by rw [ha,hb]

theorem isum_congr {a b : IVec} (h : ∀ i, i < n → a i = b i) : isum n a = isum n b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [isum,isum,ih (fun j hj => h j (by omega)),h n (by omega)]

theorem direct_eq (h : Ordered m n F) (hi : i < n) :
    direct n F i = evalRow n F (direct n F) i := by
  rw [direct,evalRow,evalRow]
  refine addEq (congrArg (F.u i + ·) (isum_congr ?_)) (isum_congr ?_)
  · intro j hj
    by_cases e : F.A i j = 0
    · simp only [e,Int.zero_mul]
    · rw [dite_eq_left (h.linear i hi j hj e)]
  · intro j hj
    apply isum_congr; intro k hk
    by_cases e : F.Q i j k = 0
    · simp only [e,Int.zero_mul]
    · obtain ⟨hj',hk'⟩ := h.parents hi hj hk e
      rw [dite_eq_left hj',dite_eq_left hk']

theorem direct_solution (h : Ordered m n F) : Solution n (liftInt F) (asRat (direct n F)) := by
  intro i hi
  rw [asRat, direct_eq h hi, evalRow, Rat.intCast_add, Rat.intCast_add, cast_sum, cast_sum]
  refine addEq (congrArg ((F.u i : Rat) + ·) (rs_congr ?_)) (rs_congr ?_)
  · intro j _; exact Rat.intCast_mul ..
  · intro j _
    rw [asRat, cast_sum]
    apply rs_congr; intro k _
    rw [asRat, Rat.intCast_mul, Rat.intCast_mul]; rfl

theorem cast_inj {x y : Int} (h : (x : Rat) = y) : x = y :=
  Int.le_antisymm (Rat.intCast_le_intCast.mp (by rw [h]; exact Rat.le_refl))
    (Rat.intCast_le_intCast.mp (by rw [h]; exact Rat.le_refl))

theorem iterate_direct (h : Ordered m n F) (r : Nat) (hi : i < n) :
    iterate m n F r i = if level m i < 2^r then direct n F i else 0 := by
  apply cast_inj
  have e := iterate_eq h (direct_solution h) r hi
  split
  next he => exact e.trans (ite_eq_left he)
  next he => exact (e.trans (ite_eq_right he)).trans Rat.intCast_zero.symm

theorem solve_direct (h : Ordered m n F) (hi : i < n) : solve m n F i = direct n F i :=
  cast_inj (solve_eq h (direct_solution h) hi)

#print axioms direct_solution
#print axioms iterate_direct
#print axioms solve_direct

end CCV.MixedSeries
