import CCV.OutCursor.RoutePatch
import CCV.OutCursor.Layout
import CCV.BuildCursor.Arith
import CCV.MixedCursor.Interface
import CCV.MixedSchedule.Outputs

namespace CCV.OutCursor
open BuildCursor IndexExpr MixedCursor MixedSchedule StageCursor
open Sharing (Bus slots)

private def routeCells (P : E) : E :=
  ((Level.fixed 1).plus (.ceil (17 * Form.ofExpr P))).slots.term

private def routeCost (P N : E) : E := Layout.source P N * routeCells P

private def tapeColumn (P N c d : E) (x : Wire) : Wire :=
  rewire x ((.var 0 * N.wk + c.wk) * (Layout.source P N).wk + d.wk)

private def routeMux (P N : E) (p : Panel) (x : Wire) (e c : E) : Plan Wire := fun b =>
  let s := routeCells P
  ⟨routeCost P N, roots s b, fun j =>
    let d := j/s
    MuxCursor.Code.ofPatch (RoutePatch.query (17*P) s (b+d*s) (j%s)
      (fun r => p e (r+3)) (tapeColumn P N c d x))⟩

/-- The physical output layout is port, coordinate, bit, padded selector slot. -/
def route (P N : E) (p : Panel) (x : Wire) : Plan Grid :=
  tabulate (2*P) (N * routeCost P N) fun e =>
    tabulate N (routeCost P N) (routeMux P N p x e)

variable {z i : Nat} {p : Panel} {Q : RowLayout.Grid} {x : Wire} {X : Bus}

private theorem routeCells_eq (P : E) : val z i (routeCells P) = slots (Route.height (val z i P)) :=
  ((Level.fixed 1).plus (.ceil (17 * Form.ofExpr P))).slots.spec z (arg i)

private theorem routeCost_eq (P N : E) :
    val z i (routeCost P N) = Route.cost (val z i P) (val z i N) :=
  congr (congrArg Nat.mul (Layout.source_eq z i P N)) (routeCells_eq P)

private theorem tapeColumn_ok (P N c d : E) (hx : BusOK z i x X) :
    BusOK z i (tapeColumn P N c d x) (fun r =>
      X (Route.wire (val z i N) (val z i P) r (val z i c) (val z i d))) := by
  apply hx.rewire (Y := fun r => Route.wire (val z i N) (val z i P) r (val z i c) (val z i d))
  intro r
  change (r * wireVal z i N.wk r + wireVal z i c.wk r) *
    wireVal z i (Layout.source P N).wk r + wireVal z i d.wk r = _
  rw [wk, wk, wk, wk, Layout.source_eq]; rfl

private theorem routeMux_models (P N : E) (hp : PanelOK z i p Q) (hx : BusOK z i x X) (e c : E) :
    Models z i (BusOK z i) (routeMux P N p x e c)
      (Route.muxB (val z i P) (val z i N) Q X (val z i e) (val z i c)) := by
  intro b
  have hs := routeCells_eq (z := z) (i := i) P
  refine ⟨routeCost_eq P N, ?_, ?_⟩
  · intro d
    refine (roots_ok (routeCells P) b z i d).trans ?_
    rw [hs]; rfl
  · intro j r hi _
    let s := routeCells P
    have ha : Table z i (PinOK z i) (fun t => p e (t+3)) (fun t => Q (val z i e) (t+3)) :=
      fun t => hp e (t+3)
    have hj : val z i (j%s) < slots (Route.height (val z i P)) := by
      change val z i j % val z i (routeCells P) < _
      rw [hs]; exact Nat.mod_lt _ (Sharing.slots_pos _)
    simp only [Route.muxB, Sharing.parB, Sharing.patch, ← hs]
    exact MuxCursor.Code.patch_spec (RoutePatch.query_matches (17*P) s (b+j/s*s) (j%s)
      ha (tapeColumn_ok P N c (j/s) hx) hs hj) hi

theorem route_models (P N : E) (hp : PanelOK z i p Q) (hx : BusOK z i x X) :
    Models z i (GridOK z i) (route P N p x)
      (Route.allB (val z i P) (val z i N) Q X) := by
  have hc := routeCost_eq (z := z) (i := i) P N
  rw [route, Route.allB, ← hc]
  refine tabulate_models (R := ColsOK z i) ?_ (fun _ _ _ => rfl)
  intro e
  exact tabulate_models (routeMux_models P N hp hx e) (fun _ _ _ => hc.symm)

#print axioms route_models

end CCV.OutCursor
