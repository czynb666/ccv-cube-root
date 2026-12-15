import CCV.MixedSeries.Algorithm

namespace CCV.MixedSeries
open Series

def asRat (x : IVec) : Seq := fun i => x i
def asMat (A : IMat) : Mat := fun i => asRat (A i)

theorem cast_sum (n : Nat) (f : IVec) : (isum n f : Rat) = rs n (asRat f) := by
  induction n with
  | zero => exact Rat.intCast_zero
  | succ n ih => rw [isum, Rat.intCast_add, ih, rs_succ]; rfl

theorem rs_zero_of {n : Nat} {f : Seq} (h : ∀ i, i < n → f i = 0) : rs n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rs_succ, ih (fun i hi => h i (by omega)), h n (by omega), Rat.add_zero]

theorem rs_switch (n b : Nat) (f : Mat) :
    rs n (fun i => rs b (f i)) = rs b (fun j => rs n fun i => f i j) := by
  induction b with
  | zero => exact rs_zero_of (fun _ _ => rfl)
  | succ b ih => simp only [rs_succ, rs_add, ih]

theorem rs_right (n : Nat) (f : Seq) (a : Rat) :
    rs n f * a = rs n (fun j => f j * a) := by
  rw [Rat.mul_comm, ← rs_mul]
  exact rs_congr (fun _ _ => Rat.mul_comm _ _)

theorem cast_mm (n : Nat) (a b : IMat) : asMat (imm n a b) = mm n (asMat a) (asMat b) := by
  funext i j
  simp only [asMat, asRat, imm, mm, cast_sum]
  exact rs_congr (fun _ _ => Rat.intCast_mul ..)

theorem cast_product (n : Nat) (A : IMat) (x : IVec) :
    asRat (product n A x) = mv n (asMat A) (asRat x) := by
  funext i
  simp only [product, mv, asMat, asRat, cast_sum]
  exact rs_congr (fun _ _ => Rat.intCast_mul ..)

/-- No entrywise size, sign, quantization, or stochasticity condition. -/
theorem cast_doubling (n : Nat) (A : IMat) (d : Nat) :
    asMat (idbl 0 n A d).1 = (dbl n (asMat A) d).1 ∧
    asMat (idbl 0 n A d).2 = (dbl n (asMat A) d).2 := by
  induction d with
  | zero =>
    refine ⟨rfl,?_⟩
    funext i j
    change (mark (radix 0) i j : Rat) = eye i j
    unfold mark eye
    split <;> simp [radix]
  | succ d ih =>
    simp only [idbl, dbl, cast_mm, ih.1, true_and]
    funext i j
    rw [ma, ← ih.2, ← ih.1, ← cast_mm]
    simp only [asMat, asRat, Nat.mul_zero, radix, Nat.pow_zero, Int.ofNat_one, Int.mul_one,
      Rat.intCast_add]

theorem cast_solve (n : Nat) (A : IMat) (u : IVec) :
    asRat (solveLinear n A u) = mv n (dbl n (asMat A) (rounds n)).2 (asRat u) := by
  rw [solveLinear, cast_product, (cast_doubling n A _).2]

variable {m n i t : Nat} {A : IMat} {u : IVec} {x : Seq}

private theorem power_upper {P : Mat} (hp : Tri n P) {j : Nat} (hi : i < n) (hij : i < j)
    (d : Nat) : dblPower n P d i j = 0 := by
  induction d generalizing i with
  | zero => exact ite_eq_right (Nat.ne_of_lt hij)
  | succ d ih =>
    rw [dblPower]
    apply rs_zero_of
    intro k hk
    by_cases hki : i ≤ k
    · rw [hp _ hi _ hk hki, Rat.zero_mul]
    · rw [ih hk (by omega), Rat.mul_zero]

/-- Later orders may have arbitrary right-hand sides. Restricting the
    dimension in the proof does not change the executed matrix product. -/
theorem linear_prefix (ht : Tri n (asMat A))
    (he : ∀ j, j < n → level m j < t → x j = mv n (asMat A) x j + asRat u j)
    (hi : i < n) (hl : level m i < t) : asRat (solveLinear n A u) i = x i := by
  let y : Seq := fun j => if level m j < t then x j else 0
  let v : Seq := fun j => if level m j < t then asRat u j else y j - mv n (asMat A) y j
  have eq (j : Nat) (hj : j < n) : y j = mv n (asMat A) y j + v j := by
    by_cases h : level m j < t
    · have hxy : mv n (asMat A) y j = mv n (asMat A) x j := by
        apply rs_congr
        intro k hk
        by_cases hkj : j ≤ k
        · rw [ht _ hj _ hk hkj, Rat.zero_mul, Rat.zero_mul]
        · have hp := Nat.lt_of_le_of_lt (level_mono (show k ≤ j by omega)) h
          rw [show y k = x k from ite_eq_left hp]
      rw [hxy, show v j = asRat u j from ite_eq_left h, show y j = x j from ite_eq_left h, he j hj h]
    · rw [show v j = y j - mv n (asMat A) y j from ite_eq_right h]
      grind
  rw [cast_solve, ← show y i = x i from ite_eq_left hl, ← dbl_solve ht (rounds_cover n) eq hi]
  apply rs_congr
  intro j hj
  by_cases h : level m j < t
  · rw [show v j = asRat u j from ite_eq_left h]
  · have hij : i < j := level_lt (Nat.lt_of_lt_of_le hl (Nat.le_of_not_gt h))
    have hz : (dbl n (asMat A) (rounds n)).2 i j = 0 := by
      rw [(dbl_geometric _ _ hi hj).2]
      exact rs_zero_of fun d _ => power_upper ht hi hij d
    rw [hz, Rat.zero_mul, Rat.zero_mul]

#print axioms cast_doubling
#print axioms linear_prefix

end CCV.MixedSeries
