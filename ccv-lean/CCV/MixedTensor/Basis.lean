import CCV.MixedTensor.Core

namespace CCV.MixedTensor

open CCV.Spin CCV.Spin.Coordinates CCV.Slots.Recip
open CCV.Series (Seq rs rs_zero rs_succ rs_congr rs_mul)

variable {k : Nat}

private theorem coord_basis (i c : Nat) (hc : c < k+1) :
    coord (basis k i) c = if i = c then 1 else 0 := by
  cases c with
  | zero => rfl
  | succ j =>
    have hj := Nat.lt_of_succ_lt_succ hc
    rw [coord, dite_eq_left hj]
    exact Grid.coord (if i = 0 then 1 else 0)
      (fun p : Fin k => if i = p.val+1 then 1 else 0) (Fin.castSucc ⟨j, hj⟩) hj

private theorem rs_pick (x : Seq) (n c : Nat) :
    rs n (fun i => (if i = c then 1 else 0) * x i) = if c < n then x c else 0 := by
  induction n with
  | zero => rw [rs_zero, ite_eq_right (Nat.not_lt_zero c)]
  | succ n ih =>
    rw [rs_succ, ih]
    by_cases h : n = c
    · subst c
      rw [ite_eq_right (Nat.lt_irrefl n), ite_eq_left rfl, Rat.one_mul, Rat.zero_add,
        ite_eq_left (Nat.lt_succ_self n)]
    · simp only [ite_eq_right h, Rat.zero_mul, Rat.add_zero, show c < n+1 ↔ c < n by omega]

private theorem lin_sum (f : Mat (k+1) → Rat) (hf : Lin f) (x : Seq) (n : Nat) :
    f (matSum (fun i => scl (x i) (basis k i)) n) =
      rs (n+1) (fun i => f (basis k i) * x i) := by
  induction n with
  | zero => rw [matSum, hf.scl, rs_succ, rs_zero, Rat.zero_add, Rat.mul_comm]
  | succ n ih => rw [matSum, hf.add, ih, hf.scl, rs_succ (n+1), Rat.mul_comm (x (n+1))]

/-- Agreement on the scalar and the free vector entries suffices on the centered plane. -/
private theorem reconstruct (X : Mat (k+1)) (hX : Centered X) :
    matSum (fun i => scl (coord X i) (basis k i)) k = X := by
  let S := matSum (fun i => scl (coord X i) (basis k i)) k
  have hb (i : Nat) : Centered (basis k i) := centered _
  have hs : Centered S := matSum_centered _ (fun i _ => (hb i).scl _)
  have he (c : Nat) (hc : c < k+1) : coord S c = coord X c := by
    have hl : Lin (fun A : Mat (k+1) => coord A c) :=
      ⟨fun A B => coord_add A B c, fun t A => coord_scl t A c⟩
    refine (lin_sum _ hl (coord X) k).trans ?_
    simp only [coord_basis _ c hc, rs_pick, ite_eq_left hc]
  have h : encode S = encode X := by
    refine Prod.ext (he 0 (Nat.succ_pos k)) (funext fun i => ?_)
    simpa only [encode, coord, dite_eq_left i.isLt] using he (i.val+1) (Nat.succ_lt_succ i.isLt)
  exact (recover hs).symm.trans ((congrArg decode h).trans (recover hX))

theorem expand (f : Mat (k+1) → Rat) (hf : Lin f) (X : Mat (k+1)) (hX : Centered X) :
    f X = rs (k+1) (fun i => f (basis k i) * coord X i) :=
  (congrArg f (reconstruct X hX).symm).trans (lin_sum f hf (coord X) k)

theorem expand₂ (f : Mat (k+1) → Mat (k+1) → Rat) (hl : ∀ Y, Lin (fun X => f X Y))
    (hr : ∀ X, Lin (f X)) (X Y : Mat (k+1)) (hx : Centered X) (hy : Centered Y) :
    f X Y = rs (k+1) (fun i => rs (k+1) (fun j =>
      f (basis k i) (basis k j) * (coord X i * coord Y j))) := by
  refine (expand _ (hl Y) X hx).trans ?_
  apply rs_congr
  intro i _
  rw [expand _ (hr (basis k i)) Y hy, Rat.mul_comm, ← rs_mul]
  apply rs_congr
  intro j _
  rw [← Rat.mul_assoc, Rat.mul_comm (coord X i), Rat.mul_assoc]

#print axioms coord_basis
#print axioms rs_pick
#print axioms lin_sum
#print axioms reconstruct
#print axioms expand
#print axioms expand₂

end CCV.MixedTensor
