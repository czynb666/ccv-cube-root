import CCV.Encoding.TreeFold

namespace CCV.TreeCursor.Fold
open Words Encoding

def tree (c : Bool) (m : Nat) (f : Nat → Expr) :=
  if c then allTree m f else anyTree m f

-- A local name for the private recurrence, checked by definitional equality.
private def go (c : Bool) (n : Nat) (g : Nat → Expr) : Expr :=
  if n = 0 then .lit c else if n = 1 then g 0 else
    let l := n / 2
    (if c then Expr.and else Expr.or) (go c l g) (go c (n - l) fun i => g (l + i))
termination_by n
decreasing_by all_goals omega

private theorem tree_eq (c : Bool) (m : Nat) (f : Nat → Expr) : tree c m f = go c m f := by
  cases c <;> with_unfolding_all rfl

theorem tree_zero (c : Bool) (f : Nat → Expr) : tree c 0 f = .lit c := by
  rw [tree_eq, go, ite_eq_left rfl]

theorem tree_one (c : Bool) (f : Nat → Expr) : tree c 1 f = f 0 := by
  rw [tree_eq, go, ite_eq_right (by decide), ite_eq_left rfl]

theorem tree_split (c : Bool) (f : Nat → Expr) {m : Nat} (hm : 1 < m) :
    tree c m f = (if c then Expr.and else Expr.or)
      (tree c (m / 2) f) (tree c (m - m / 2) fun i => f (m / 2 + i)) := by
  simp only [tree_eq]
  rw [go, ite_eq_right (by omega), ite_eq_right (by omega)]

#print axioms tree_zero
#print axioms tree_one
#print axioms tree_split

end CCV.TreeCursor.Fold
