import CCV.GridCursor.Address
import CCV.GridCursor.Product
import CCV.GridCursor.Grid
import CCV.AluCursor.Main
import CCV.MixedCursor.Interface

namespace CCV.GridCursor
open BuildCursor StageCursor

def product (W span w k : E) (f : Cols) : Plan Wire :=
  productWith (multiplier W) span w k f

theorem product_models {z i t : Nat} (W : E) {span : E} (w k : E) {f F}
    (ht : val z i span = 2^t) (hf : ColsOK z i f F) :
    Models z i (BusOK z i) (product W span w k f)
      (MixedClear.prodB (val z i W) t (val z i w) (val z i k) F) :=
  productWith_models W w k (multiplier_law z i W) ht hf

theorem product_out {z i t : Nat} (W : E) {span : E} (w k b : E) {f F}
    (ht : val z i span = 2^t) (hf : ColsOK z i f F) (j : Nat) :
    wireVal z i (product W span w k f b).out j =
      productRoot (val z i b) (val z i W) t (val z i w) (val z i k) F j :=
  ((product_models W w k ht hf b).out j).trans (congrFun (prodB_out ..) j)

def arithmeticWith (a : Alu) : MixedCursor.Arithmetic where
  product := product
  grid := grid a
  product_models := product_models
  grid_models := grid_models a

def arithmetic : MixedCursor.Arithmetic := arithmeticWith AluCursor.alu

#check (arithmetic : CCV.MixedCursor.Arithmetic)
#print axioms product_models
#print axioms product_out
#print axioms grid_models
#print axioms grid_out
#print axioms arithmetic

end CCV.GridCursor
