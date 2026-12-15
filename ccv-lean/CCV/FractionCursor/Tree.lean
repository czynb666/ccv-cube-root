import CCV.FractionCursor.Layout
import CCV.FractionCursor.PostGate

namespace CCV.FractionCursor
open BuildCursor MixedCursor IndexExpr
open MixedClear (Port)
open MixedCoefficients.Ports (plusB treeB tree_size)

set_option autoImplicit false

private def source (n : E) (e : Fraction) (f : E → Fraction) (a : E) :=
  switchPair a n (f a) e

private def subtree (join : PairPlan) (w T stop : E) (alias : Fraction) :=
  switchPair T 2 alias (mergeRoots join w (stop-mergeStride w))

private def selected (join : PairPlan) (w n : E) (e : Fraction) (f : E → Fraction)
    (b k u a : E) : Block Fraction :=
  let m := mergeStride w
  let start := b + k*m
  let x := subtree join w u (start-(u-1)*m) (source n e f a)
  let y := subtree join w u start (source n e f (a+u))
  join w x y start

/-- `T` is the padded leaf count. A query constructs just the selected
    merge, using one postorder rank for both numerator and denominator. -/
def tree (join : PairPlan) (w T n : E) (e : Fraction) (f : E → Fraction) : Plan Fraction := fun b =>
  let m := mergeStride w
  let size := (T-1)*m
  ⟨size, subtree join w T (b+size) (source n e f 0), fun j =>
    let k := j/m
    (selected join w n e f b k (Post.half T k) (Post.first T k)).emit (j%m)⟩

variable {join : PairPlan} {z i H : Nat} {T : E}
  {e : Fraction} {f : E → Fraction} {empty : Port} {F : Nat → Port}

private theorem source_ok (n : E) (he : FractionOK z i e empty)
    (hf : Table z i (FractionOK z i) f F) (a : E) :
    FractionOK z i (source n e f a) (leaf (val z i n) empty F (val z i a)) :=
  switchPair_ok a n (hf a) he

private theorem subtree_ok (h : Pairs join plusB) (w T stop : E) (he : FractionOK z i e empty) :
    FractionOK z i (subtree join w T stop e)
      (result (val z i T) (val z i (mergeStride w)) (val z i stop) (mergeOut (val z i w)) empty) :=
  switchPair_ok T 2 he (mergeRoots_ok h z i w (stop-mergeStride w))

private theorem selected_gate (h : Pairs join plusB) (w n : E) (he : FractionOK z i e empty)
    (hf : Table z i (FractionOK z i) f F) (b k u a j : E) {r : Nat} (hi : i < (z+2)^r)
    (hit : Post.Hit (2^H) (val z i k) (val z i u) (val z i a))
    (hj : val z i j < val z i (mergeStride w)) :
    ((selected join w n e f b k u a).emit j r).Spec z i
      ((treeB (val z i w) empty H (val z i n) F (val z i b)).gate
        (val z i k * val z i (mergeStride w) + val z i j)) := by
  rw [hit_gate (merge_size z i w) (merge_addr _) hit hj]
  let start := b + k*mergeStride w
  have hx := subtree_ok h w u (start-(u-1)*mergeStride w) (source_ok n he hf a)
  have hy := subtree_ok h w u start (source_ok n he hf (a+u))
  exact (h w hx hy start).gate j r hi (by rw [merge_size z i w]; exact hj)

theorem tree_models (h : Pairs join plusB) (w n : E) (hT : val z i T = 2^H)
    (he : FractionOK z i e empty) (hf : Table z i (FractionOK z i) f F) :
    Models z i (FractionOK z i) (tree join w T n e f)
      (treeB (val z i w) empty H (val z i n) F) := by
  intro b
  have size : val z i ((T-1)*mergeStride w) = Sharing.wordTreeN H (val z i (mergeStride w)) := by
    change (val z i T-1)*val z i (mergeStride w) = _
    rw [hT]; rfl
  have len : (treeB (val z i w) empty H (val z i n) F (val z i b)).size =
      Sharing.wordTreeN H (val z i (mergeStride w)) := by rw [tree_size, mergeStride_eq]
  refine ⟨size.trans len.symm, ?_, ?_⟩
  · rw [tree_result (merge_size z i w) (merge_addr _), ← size, ← hT]
    exact subtree_ok h w T (b+(T-1)*mergeStride w) (source_ok n he hf 0)
  · intro j r hi hj
    rw [len] at hj
    let m := mergeStride w
    let k := j/m
    obtain ⟨hk, hm, _, _⟩ := Sharing.parB_decode (k := 2^H-1) (n := val z i m)
      0 (fun _ => Sharing.pureB ()) hj
    have hits : ∃ u a, Post.Hit (val z i T) (val z i k) u a := by
      rw [hT]; exact Post.hit_exists hk
    have hit := Post.locate T k z (arg i) hits
    change Post.Hit (val z i T) _ _ _ at hit
    rw [hT] at hit
    have code := selected_gate h w n he hf b k (Post.half T k) (Post.first T k) (j%m) hi hit hm
    have eq : val z i k * val z i (mergeStride w) + val z i (j%m) = val z i j := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod ..
    rw [eq] at code
    exact code

#print axioms selected_gate
#print axioms tree_models

end CCV.FractionCursor
