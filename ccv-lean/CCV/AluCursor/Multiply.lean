import CCV.AluCursor.Leaves
import CCV.BuildCursor.Series

namespace CCV.AluCursor
open BuildCursor StageCursor

theorem times_spec : BinSpec BusOK times Sharing.timesB :=
  fun {_ _ _ _} w {_ _ _ _} hp hx hy => times_models w hp hx hy

/-- At height zero the multiplier returns row zero, not an adder root.
    When there are no rows, the sum's literal is at the same base. -/
theorem times_height_zero {z i : Nat} {P : E} (w b : E) {x X y Y}
    (hp : val z i P = 1) (hx : BusOK z i x X) (hy : BusOK z i y Y) (j : Nat) :
    wireVal z i (times P w x y b).out j =
      if j < val z i w then val z i b + 1 + j else val z i b := by
  refine ((times_models (H := 0) w hp hx hy b).out j).trans ?_
  simp only [Sharing.timesB, Sharing.mulWordB, Sharing.seqB, Sharing.parB, Sharing.sumTreeB,
    Sharing.wordTreeB, Sharing.pureB, Nat.zero_mul, Nat.add_zero]
  by_cases hw : val z i w = 0
  · simp only [hw, ite_true, Nat.zero_mul, Nat.add_zero, Nat.not_lt_zero, ite_false]; rfl
  · rw [ite_eq_right hw]
    exact ((partialRow_models w 0 hx hy b).out j).symm.trans
      (by simpa only [show val z i 0 = 0 by rfl, Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero]
        using partial_support z i w 0 b x y j)

theorem smul_spec : BinSpec BusOK signedMul Sharing.sMulWordB :=
  fun {_ _ _ _} w {_ _ _ _} hp hx hy => signedMul_models w hp hx hy

/-- The signed accumulator is `2*w` bits wide, not `4*w`. The stride
    actually used in the dot product agrees with the emitted segment. -/
theorem signed_stride {z i H : Nat} {P : E} (w b : E) {x X y Y}
    (hp : val z i P = 2^H) (hx : BusOK z i x X) (hy : BusOK z i y Y) :
    val z i (signedMul P w x y b).size = val z i (signedSize P w) :=
  (smul_spec w hp hx hy b).size.trans ((Sharing.sMulWordB_size ..).trans (signedSize_eq w hp).symm)

#print axioms times_spec
#print axioms times_height_zero
#print axioms smul_spec
#print axioms signed_stride

end CCV.AluCursor
