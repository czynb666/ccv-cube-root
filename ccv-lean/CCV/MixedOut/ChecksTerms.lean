import CCV.MixedOut.Base

namespace CCV.MixedOut.Checks

open MixedSchedule

variable {a n k P : Nat}

structure Comparison (n : Nat) where
  left : Term n 7
  right : Term n 7

def Comparison.eval (c : Comparison n) (u : Cell P n) : Bool :=
  decide (c.left.val u ≤ c.right.val u)

/-- All comparisons use the same word width, including the scalar cutoff. -/
private def up (x : Term n k) : (r : Nat) → Term n (k+r)
  | 0 => x
  | r+1 => .lift (up x r)

private theorem up_val (u : Cell P n) (x : Term n k) (r : Nat) :
    (up x r).val u = x.val u := by
  induction r with
  | zero => rfl
  | succ r ih => rw [up, Term.val, ih]

private def free (i : Fin (a+1)) : Term (a+1) 0 :=
  if h : i.val < a then .input (Fin.succ ⟨i.val,h⟩) else .num 0

private def vector (i : Fin (a+1)) : Term (a+1) 2 :=
  .minus (.lift (free i)) (if i = Fin.last a then .sum free else .lift (.num 0))

private def square (a : Nat) : Term (a+1) 5 :=
  .times (up (.num (a+1)) 4) (.sum fun i => .times (vector i) (vector i))

private def shifted (a : Nat) : Term (a+1) 1 := .plus .grid (.input 0)

private def weighted (a : Nat) : Term (a+1) 2 := .times (.lift (.num a)) (shifted a)

private def det (a : Nat) : Term (a+1) 6 :=
  .minus (up (.times (weighted a) (.lift (shifted a))) 2) (square a)

private def triple (a : Nat) : Term (a+1) 1 := .times (.num 3) (.input 0)

def first (a : Nat) : Comparison (a+1) := ⟨up (triple a) 6, up .grid 7⟩

def second (a : Nat) : Comparison (a+1) :=
  let b : Term (a+1) 2 := .minus (.lift .grid) (triple a)
  let left : Term (a+1) 6 := .times (up (.num 9) 5) (square a)
  let right : Term (a+1) 4 := .times (.times (up (.num a) 2) b) (.lift b)
  ⟨.lift left, up right 3⟩

private def nz (i : Fin (a+1)) : Term (a+1) 3 := .times (up (.num (a+1)) 2) (vector i)

private def plane (rhs : Term (a+1) 4) : Comparison (a+1) :=
  let g4 : Term (a+1) 1 := .times (.num 4) .grid
  ⟨.times (up (.num 3) 6) (det a), up (.times (up g4 3) rhs) 2⟩

def p (i : Fin (a+1)) : Comparison (a+1) := plane (.minus (.lift (weighted a)) (nz i))

def q (i : Fin (a+1)) : Comparison (a+1) := plane (.plus (.lift (weighted a)) (nz i))

variable (u : Cell P (a+1))

def values : Readout.Tests (a+1) Bool :=
  ⟨(first a).eval u && (second a).eval u, fun i => (p i).eval u, fun i => (q i).eval u⟩

private theorem free_val (i : Fin (a+1)) : (free i).val u = Readout.free u i := by
  rw [free, Readout.free]
  split <;> rfl

private theorem vector_val (i : Fin (a+1)) : (vector i).val u = Readout.vector u i := by
  simp only [vector, Term.val, free_val, Readout.vector]
  split
  · simp only [Term.val, free_val]
  · rfl

private theorem square_val : (square a).val u = Readout.weightedSquare u := by
  simp only [square, Term.val, up_val, vector_val, Readout.weightedSquare]

private theorem det_val : (det a).val u = Readout.shiftedDet u := by
  simp only [det, Term.val, up_val, weighted, shifted, square_val, Readout.shiftedDet]

/-- The integer signature is exact for every row, without a positivity assumption. -/
theorem values_eq : values u = Readout.tests u := by
  simp only [values, Comparison.eval, first, second, triple, p, q, plane, nz, up_val,
    Term.val, weighted, shifted, vector_val, square_val, det_val, Readout.tests]
  rfl

#print axioms values_eq

end CCV.MixedOut.Checks
