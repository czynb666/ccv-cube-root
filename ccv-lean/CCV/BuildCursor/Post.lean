import CCV.IndexExpr.Syntax

namespace CCV.BuildCursor.Post

/-- Rank of a join with child capacity `u` and first leaf `a`, in a perfect
    tree with `T` leaves. Count all joins ending strictly earlier, then
    joins of lower levels ending at the same leaf. -/
def rank (T u a : Nat) :=
  IndexExpr.total (fun k => if k = 2^k.log2 then (a+2*u-1)/(2*k) else 0) T + u.log2

def Hit (T j u a : Nat) : Prop :=
  u = 2^u.log2 ∧ a % (2*u) = 0 ∧ a+2*u ≤ T ∧ rank T u a = j

end CCV.BuildCursor.Post
