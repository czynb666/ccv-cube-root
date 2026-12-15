import CCV.IndexExpr.PortMachine
import CCV.IndexExpr.Route
import CCV.IndexExpr.Tree
import CCV.IndexExpr.Checks

namespace CCV.IndexExpr
open Replay SeriesDag

/-- The three requests have one fixed machine, independent of the input shape.
    The actual point in the DAG, both word encodings and the exact machine
    peak are certified without any premise on generation of internal gates. -/
theorem output_machine (w n m cap : Nat) (q : Port) (h : q.Valid n) :
    let L := RowLayout.inputs w n m
    let C := Encoded.graph w n m cap
    let i := q.request w n m cap
    let u := q.address w n m cap
    let W := Port.width L
    let M := Port.machine
    let init := M.start (parameter L) none (word W i)
    let out := M.stop .inp (word W u)
    i < (L+2)^7 ∧ i < 2^W ∧ u < 2^W ∧ u < C.size ∧
      C.depth u ≤ 4097 * Capacity.blocks cap * (Encoded.depthFactor * sizeBits L^3) ∧
      Run M.step M.cost (Port.space L) init out ∧
      ∃ t, Run.iter M.step init t = some out ∧ Run.peak M.step M.cost init t = Port.d*W+1 := by
  obtain ⟨hi, hu⟩ := Port.fits w m cap h
  obtain ⟨hs, hd⟩ := Port.visible w m cap h
  exact ⟨Port.request_lt w m cap h, hi, hu, hs, hd, Port.run w m cap h, Port.exact_peak w m cap h⟩

#print axioms Expr.eval_subst
#print axioms Expr.small_of_bound
#print axioms Expr.runs
#print axioms GateExpr.yields
#print axioms GateExpr.exact_peak
#print axioms GateExpr.uniform
#print axioms Expr.sends
#print axioms route
#print axioms Tree.uniform
#print axioms Tree.evaluate
#print axioms Rows.eval_terminal
#print axioms Rows.eval_flag
#print axioms Rows.eval_present
#print axioms eval_valuePin
#print axioms eval_graphSize
#print axioms Port.eval_selector
#print axioms Port.yields
#print axioms output_machine
#print axioms Port.boot
#print axioms Mux.outer_gate
#print axioms Shape.run
#print axioms Shape.route_value
#print axioms Shape.uniform

end CCV.IndexExpr
