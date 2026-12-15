import CCV.BuildCursor.Core
import CCV.MixedOut.ChecksTerms

namespace CCV.OutCursor
open BuildCursor

/-- The level is static. The coordinate in a sum and the choice of its
    branches are expressions in the external query, not Lean naturals. -/
inductive ExprT : Nat → Type where
  | input (j : E) : ExprT 0
  | num (c : E) : ExprT 0
  | grid : ExprT 0
  | lift {k} (x : ExprT k) : ExprT (k+1)
  | plus {k} (x y : ExprT k) : ExprT (k+1)
  | minus {k} (x y : ExprT k) : ExprT (k+1)
  | times {k} (x y : ExprT k) : ExprT (k+1)
  | sum {k} (x : E → ExprT k) : ExprT (k+1)
  | iteLt {k} (a b : E) (x y : ExprT k) : ExprT k

inductive Matches (z i : Nat) {n : Nat} : {k : Nat} → ExprT k → MixedOut.Term n k → Prop where
  | input {j : E} {t : Fin n} (h : val z i j = t.val) : Matches z i (.input j) (.input t)
  | num {c : E} {d : Nat} {hd : d ≤ n+9} (h : val z i c = d) : Matches z i (.num c) (.num d hd)
  | grid : Matches z i .grid .grid
  | lift {k} {x : ExprT k} {X} (hx : Matches z i x X) : Matches z i (.lift x) (.lift X)
  | plus {k} {x y : ExprT k} {X Y} {hk : k < 8} (hx : Matches z i x X) (hy : Matches z i y Y) :
      Matches z i (.plus x y) (.plus X Y hk)
  | minus {k} {x y : ExprT k} {X Y} {hk : k < 8} (hx : Matches z i x X) (hy : Matches z i y Y) :
      Matches z i (.minus x y) (.minus X Y hk)
  | times {k} {x y : ExprT k} {X Y} {hk : k < 8} (hx : Matches z i x X) (hy : Matches z i y Y) :
      Matches z i (.times x y) (.times X Y hk)
  | sum {k} {x : E → ExprT k} {X : Fin n → MixedOut.Term n k} {hk : k < 8}
      (hx : ∀ j (hj : val z i j < n), Matches z i (x j) (X ⟨val z i j, hj⟩)) :
      Matches z i (.sum x) (.sum X hk)
  | left {k} {a b : E} {x y : ExprT k} {X} (h : val z i a < val z i b) (hx : Matches z i x X) :
      Matches z i (.iteLt a b x y) X
  | right {k} {a b : E} {x y : ExprT k} {Y} (h : val z i b ≤ val z i a) (hy : Matches z i y Y) :
      Matches z i (.iteLt a b x y) Y

def PairOK (z i : Nat) {n : Nat} (x : ExprT 7 × ExprT 7) (X : MixedOut.Checks.Comparison n) :=
  Matches z i x.1 X.left ∧ Matches z i x.2 X.right

end CCV.OutCursor
