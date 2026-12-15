import CCV.GridCursor.Multiplier
import CCV.MixedClear.Base

namespace CCV.GridCursor
open Sharing BuildCursor

/-- At width zero even the sum of partial products has no internal node.
    Its only output address, at every index, is the shared false gate. -/
def mulRoots (W b : Nat) : Bus :=
  let H := Series.rounds (2*W)
  Post.result (2^H) (addN H (2*W)) (b + mulWordN H H W)
    (fun start j => root (start + j * slots (2*H+4)) (2*H+4)) (fun _ => b)

theorem mulB_out (W : Nat) (x y : Bus) (b : Nat) : (mulB W x y b).out = mulRoots W b :=
  mulWord_layout _ W (Series.rounds_cover (2*W)) x y b

/-- The two literals precede the tree. Only a height-zero tree can return
    a source address; all other outputs come from its last multiplier. -/
def productRoot (b W t w k : Nat) (F : Nat → Bus) : Bus :=
  let H := Series.rounds (2*W)
  Post.result (2^t) (mulWordN H H W) (b + MixedClear.prodN W t) (mulRoots W)
    (if 0 < k then treeLow w b (F 0) else treeUnit b (b+1) 0)

theorem prodB_out (b W t w k : Nat) (F : Nat → Bus) :
    (MixedClear.prodB W t w k F b).out = productRoot b W t w k F := by
  let H := Series.rounds (2*W)
  have h := Post.tree_result (mulWordB_size H H W) (mulB_out W) t k
    (treeUnit b (b+1) 0) (fun j => treeLow w b (F j)) (b+2)
  rw [Nat.add_assoc b] at h
  exact h

#print axioms mulB_out
#print axioms prodB_out

end CCV.GridCursor
