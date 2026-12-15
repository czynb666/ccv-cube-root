import CCV.FractionCursor.Ops
import CCV.FractionCursor.Tree

namespace CCV.FractionCursor
open BuildCursor MixedCursor
open MixedCoefficients.Ports (sumB treeB)

set_option autoImplicit false

variable (alu : StageCursor.Alu)

def sum (w n : E) (e : Fraction) (f : E → Fraction) : Plan Fraction :=
  tree (plus alu) w (cover n) n e f

theorem sum_models {z i : Nat} (w n : E) {e X f F} (he : FractionOK z i e X)
    (hf : Table z i (FractionOK z i) f F) :
    Models z i (FractionOK z i) (sum alu w n e f) (sumB (val z i w) (val z i n) X F) :=
  tree_models (plus_models alu) w n (cover_eq z i n) he hf

def fractions : Fractions where
  neg := neg alu
  plus := plus alu
  mul := mul alu
  select := select alu
  sum := sum alu
  neg_models := neg_models alu
  plus_models := plus_models alu
  mul_models := mul_models alu
  select_models := select_models alu
  sum_models := sum_models alu

/-- Empty and singleton sums allocate no gates. Both buses alias the
    chosen port at every bit index, with no bound on the index. -/
theorem sum_short {z i : Nat} (w n b : E) {e X f F} (hn : val z i n ≤ 1)
    (he : FractionOK z i e X) (hf : Table z i (FractionOK z i) f F) :
    let p := (fractions alu).sum w n e f b
    val z i p.size = 0 ∧ FractionOK z i p.out (if val z i n = 0 then X else F 0) := by
  have h := (fractions alu).sum_models w n he hf b
  have h0 : Series.rounds (val z i n) = 0 := ite_eq_left hn
  rw [sumB, h0, treeB] at h
  exact ⟨h.size, h.out⟩

#check (fractions : CCV.StageCursor.Alu → CCV.MixedCursor.Fractions)
#print axioms sum_models
#print axioms sum_short
#print axioms fractions

end CCV.FractionCursor
