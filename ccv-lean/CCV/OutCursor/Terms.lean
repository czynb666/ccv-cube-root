import CCV.OutCursor.Syntax

namespace CCV.OutCursor
open BuildCursor MixedOut

variable {z i n k : Nat}

private def up (x : ExprT k) : (r : Nat) → ExprT (k+r)
  | 0 => x
  | r+1 => .lift (up x r)

private def free (a j : E) : ExprT 0 := .iteLt j a (.input (j+1)) (.num 0)

private def vector (a j : E) : ExprT 2 :=
  .minus (.lift (free a j)) (.iteLt j a (.lift (.num 0)) (.sum (free a)))

private def square (a : E) : ExprT 5 :=
  .times (up (.num (a+1)) 4) (.sum fun j => .times (vector a j) (vector a j))

private def shifted : ExprT 1 := .plus .grid (.input 0)

private def weighted (a : E) : ExprT 2 := .times (.lift (.num a)) shifted

private def det (a : E) : ExprT 6 :=
  .minus (up (.times (weighted a) (.lift shifted)) 2) (square a)

private def triple (_a : E) : ExprT 1 := .times (.num 3) (.input 0)

def first (a : E) : ExprT 7 × ExprT 7 := ⟨up (triple a) 6, up .grid 7⟩

def second (a : E) : ExprT 7 × ExprT 7 :=
  let b : ExprT 2 := .minus (.lift .grid) (triple a)
  let left : ExprT 6 := .times (up (.num 9) 5) (square a)
  let right : ExprT 4 := .times (.times (up (.num a) 2) b) (.lift b)
  ⟨.lift left, up right 3⟩

private def nz (a j : E) : ExprT 3 := .times (up (.num (a+1)) 2) (vector a j)

private def plane (a : E) (rhs : ExprT 4) : ExprT 7 × ExprT 7 :=
  let g4 : ExprT 1 := .times (.num 4) .grid
  ⟨.times (up (.num 3) 6) (det a), up (.times (up g4 3) rhs) 2⟩

def planeP (a j : E) : ExprT 7 × ExprT 7 := plane a (.minus (.lift (weighted a)) (nz a j))

def planeQ (a j : E) : ExprT 7 × ExprT 7 := plane a (.plus (.lift (weighted a)) (nz a j))

-- Local names for the private subterms of Checks; the public results below
-- check definitional equality against the original comparisons.
private def upT (x : Term n k) : (r : Nat) → Term n (k+r)
  | 0 => x
  | r+1 => .lift (upT x r)

private theorem up_ok (r : Nat) {x : ExprT k} {X : Term n k} (h : Matches z i x X) :
    Matches z i (up x r) (upT X r) := by
  induction r with
  | zero => exact h
  | succ r ih => exact .lift ih

private def freeT {a : Nat} (j : Fin (a+1)) : Term (a+1) 0 :=
  if h : j.val < a then .input (Fin.succ ⟨j.val,h⟩) else .num 0

private theorem free_ok (a j : E) (hj : val z i j < val z i a + 1) :
    Matches z i (free a j) (freeT (a := val z i a) ⟨val z i j,hj⟩) := by
  dsimp only [freeT]
  by_cases h : val z i j < val z i a
  · rw [dite_eq_left h]
    exact .left h (.input rfl)
  · rw [dite_eq_right h]
    exact .right (Nat.le_of_not_lt h) (.num rfl)

private def vectorT {a : Nat} (j : Fin (a+1)) : Term (a+1) 2 :=
  .minus (.lift (freeT j)) (if j = Fin.last a then .sum freeT else .lift (.num 0))

private theorem vector_ok (a j : E) (hj : val z i j < val z i a + 1) :
    Matches z i (vector a j) (vectorT (a := val z i a) ⟨val z i j,hj⟩) := by
  unfold vector vectorT
  refine .minus (.lift (free_ok a j hj)) ?_
  by_cases h : val z i j < val z i a
  · have ne : (⟨val z i j,hj⟩ : Fin (val z i a + 1)) ≠ Fin.last (val z i a) :=
      fun e => Nat.ne_of_lt h (congrArg Fin.val e)
    rw [ite_eq_right ne]
    exact .left h (.lift (.num rfl))
  · have eq : (⟨val z i j,hj⟩ : Fin (val z i a + 1)) = Fin.last (val z i a) :=
      Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.le_of_not_lt h))
    rw [ite_eq_left eq]
    exact .right (Nat.le_of_not_lt h) (.sum (free_ok a))

private def squareT (a : Nat) : Term (a+1) 5 :=
  .times (upT (.num (a+1)) 4) (.sum fun j => .times (vectorT j) (vectorT j))

private theorem square_ok (a : E) : Matches z i (square a) (squareT (val z i a)) :=
  .times (up_ok 4 (.num rfl)) (.sum fun j hj => .times (vector_ok a j hj) (vector_ok a j hj))

private theorem triple_ok (a : E) : Matches z i (triple a)
    (.times (.num 3) (.input 0) : Term (val z i a + 1) 1) := .times (.num rfl) (.input rfl)

theorem first_ok (a : E) : PairOK z i (first a) (Checks.first (val z i a)) :=
  ⟨up_ok 6 (triple_ok a), up_ok 7 .grid⟩

theorem second_ok (a : E) : PairOK z i (second a) (Checks.second (val z i a)) := by
  have hb : Matches z i (.minus (.lift .grid) (triple a))
      (.minus (.lift .grid) (.times (.num 3) (.input 0)) : Term (val z i a + 1) 2) :=
    .minus (.lift .grid) (triple_ok a)
  exact ⟨.lift (.times (up_ok 5 (.num rfl)) (square_ok a)),
    up_ok 3 (.times (.times (up_ok 2 (.num rfl)) hb) (.lift hb))⟩

private def weightedT (a : Nat) : Term (a+1) 2 :=
  .times (.lift (.num a)) (.plus .grid (.input 0))

private theorem weighted_ok (a : E) : Matches z i (weighted a) (weightedT (val z i a)) :=
  .times (.lift (.num rfl)) (.plus .grid (.input rfl))

private theorem nz_ok (a j : E) (hj : val z i j < val z i a + 1) :
    Matches z i (nz a j) (.times (upT (.num (val z i a + 1)) 2)
      (vectorT (a := val z i a) ⟨val z i j,hj⟩)) :=
  .times (up_ok 2 (.num rfl)) (vector_ok a j hj)

private def planeT {a : Nat} (rhs : Term (a+1) 4) : Checks.Comparison (a+1) :=
  let d : Term (a+1) 6 :=
    .minus (upT (.times (weightedT a) (.lift (.plus .grid (.input 0)))) 2) (squareT a)
  let g4 : Term (a+1) 1 := .times (.num 4) .grid
  ⟨.times (upT (.num 3) 6) d, upT (.times (upT g4 3) rhs) 2⟩

private theorem plane_ok (a : E) {x : ExprT 4} {X : Term (val z i a + 1) 4}
    (h : Matches z i x X) : PairOK z i (plane a x) (planeT X) :=
  ⟨.times (up_ok 6 (.num rfl))
    (.minus (up_ok 2 (.times (weighted_ok a) (.lift (.plus .grid (.input rfl))))) (square_ok a)),
   up_ok 2 (.times (up_ok 3 (.times (.num rfl) .grid)) h)⟩

theorem planeP_ok (a j : E) (hj : val z i j < val z i a + 1) :
    PairOK z i (planeP a j) (Checks.p (a := val z i a) ⟨val z i j,hj⟩) :=
  plane_ok a (.minus (hk := by decide) (.lift (weighted_ok a)) (nz_ok a j hj))

theorem planeQ_ok (a j : E) (hj : val z i j < val z i a + 1) :
    PairOK z i (planeQ a j) (Checks.q (a := val z i a) ⟨val z i j,hj⟩) :=
  plane_ok a (.plus (hk := by decide) (.lift (weighted_ok a)) (nz_ok a j hj))

#print axioms first_ok
#print axioms second_ok
#print axioms planeP_ok
#print axioms planeQ_ok

end CCV.OutCursor
