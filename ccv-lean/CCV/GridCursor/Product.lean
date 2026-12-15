import CCV.GridCursor.Core
import CCV.MixedClear.Base

namespace CCV.GridCursor
open BuildCursor StageCursor

/-- The neutral leaf and all zero-extended factors share two literal gates. -/
def productWith (d : Merge) (span w k : E) (f : Cols) : Plan Wire :=
  chain (literal false) fun a =>
  chain (literal true) fun b =>
  d.tree span k (concat 1 b.wk a.wk) (fun j => concat w (f j) a.wk)

theorem productWith_models {z i t : Nat} {d : Merge} {out} (W : E) {span : E} (w k : E) {f F}
    (hd : d.Law z i (mulB (val z i W)) out) (ht : val z i span = 2^t)
    (hf : ColsOK z i f F) :
    Models z i (BusOK z i) (productWith d span w k f)
      (MixedClear.prodB (val z i W) t (val z i w) (val z i k) F) := by
  unfold productWith MixedClear.prodB Sharing.prodWideB Sharing.prodLitsB
  refine (literal_models z i false).chain fun a A ha => ?_
  refine (literal_models z i true).chain fun b B hb => ?_
  refine hd.tree ht k ?_ ?_
  · intro j
    refine (hb.broadcast.concat ha.broadcast 1 j).trans ?_
    cases j <;> rfl
  · exact fun j => (hf j).concat ha.broadcast w

#print axioms productWith_models

end CCV.GridCursor
