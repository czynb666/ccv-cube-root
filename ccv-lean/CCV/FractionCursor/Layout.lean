import CCV.MixedCursor.Parts
import CCV.BuildCursor.Series
import CCV.IndexExpr.Costs
import CCV.EngineCursor.Dot

namespace CCV.FractionCursor
open BuildCursor MixedCursor IndexExpr
open MixedClear (Port)
open MixedCoefficients.Ports (plusB plusN plus_size pairB crossB productB)

set_option autoImplicit false

def mergeStride (w : E) : E :=
  let W := Form.ofExpr w + 2
  (Sizes.zdot W 2 + Sizes.zdot W 1).term

theorem mergeStride_eq (z i : Nat) (w : E) :
    val z i (mergeStride w) = plusN (val z i w) :=
  let W := Form.ofExpr w + 2
  (Sizes.zdot W 2 + Sizes.zdot W 1).spec z (arg i)

theorem merge_size (z i : Nat) (w : E) (x y : Port) (b : Nat) :
    (plusB (val z i w) x y b).size = val z i (mergeStride w) :=
  (plus_size ..).trans (mergeStride_eq z i w).symm

-- Only addresses are taken from this instance. The gate emitter uses the
-- actual operands; neither multiplication nor summation reads them for layout.
private def probe : Fraction := ⟨0, 0⟩
private def probePort : Port := ⟨fun _ => 0, fun _ => 0⟩

private theorem probe_ok (z i : Nat) : FractionOK z i probe probePort :=
  ⟨fun _ => rfl, fun _ => rfl⟩

def mergeOut (B b : Nat) : Port := (plusB B probePort probePort b).out

theorem merge_addr (B : Nat) (x y : Port) (b : Nat) :
    (plusB B x y b).out = mergeOut B b := by
  have dotSize (W n : Nat) (u v : Nat → Sharing.Bus) (s : Nat) :
      (SeriesDag.zdotB W n u v s).size = SeriesDag.zdotN W n := Sharing.sDotWordB_size ..
  simp only [mergeOut, plusB, pairB, crossB, productB, Sharing.seqB, Sharing.pureB, dotSize]
  refine congr (congrArg Port.mk ?_) ?_ <;> exact EngineCursor.dot_out ..

def mergeRoots (join : PairPlan) (w b : E) : Fraction := (join w probe probe b).out

theorem mergeRoots_ok {join : PairPlan} (h : Pairs join plusB) (z i : Nat) (w b : E) :
    FractionOK z i (mergeRoots join w b) (mergeOut (val z i w) (val z i b)) :=
  (h w (probe_ok z i) (probe_ok z i) b).out

def switchPair (j k : E) (x y : Fraction) : Fraction :=
  ⟨switch j k x.num y.num, switch j k x.den y.den⟩

theorem switchPair_ok {z i : Nat} (j k : E) {x y : Fraction} {X Y : Port}
    (hx : FractionOK z i x X) (hy : FractionOK z i y Y) :
    FractionOK z i (switchPair j k x y) (if val z i j < val z i k then X else Y) := by
  have hn := switch_ok j k hx.num hy.num
  have hd := switch_ok j k hx.den hy.den
  split <;> rename_i h
  · rw [ite_eq_left h] at hn hd
    exact ⟨hn, hd⟩
  · rw [ite_eq_right h] at hn hd
    exact ⟨hn, hd⟩

#print axioms mergeStride_eq
#print axioms merge_addr
#print axioms mergeRoots_ok
#print axioms switchPair_ok

end CCV.FractionCursor
