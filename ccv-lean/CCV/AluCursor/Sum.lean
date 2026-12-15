import CCV.BuildCursor.Series
import CCV.StageCursor.Operators

namespace CCV.AluCursor
open BuildCursor StageCursor IndexExpr

theorem zsum_stride {z i : Nat} (W n b : E) {x X} (hx : ColsOK z i x X) :
    val z i (zsum W n x b).size = val z i (Sizes.zsum (.ofExpr W) (.ofExpr n)).term :=
  (zsum_models W n hx b).size.trans ((Sharing.sumTreeB_size ..).trans
    ((Sizes.zsum (.ofExpr W) (.ofExpr n)).spec z (arg i)).symm)

/-- The literal still occupies one slot at tree height zero. The alias
    is a whole bus, not just the bits below the accumulator width. -/
theorem sum_height_zero {z i H : Nat} {P T : E} (w n b : E) {f F}
    (hP : val z i P = 2^H) (hT : val z i T = 1) (hf : ColsOK z i f F) :
    val z i (sumTree P T w n f b).size = 1 ∧
    BusOK z i (sumTree P T w n f b).out (if val z i n = 0 then fun _ => val z i b else F 0) := by
  have h := sumTree_models (t := 0) w n hP hT hf b
  exact ⟨h.size, h.out⟩

#print axioms zsum_stride
#print axioms sum_height_zero

end CCV.AluCursor
