import CCV.Lift.Bridge
import CCV.Lift.MixedExpr

namespace CCV.Lift.Mixed

open CCV.Model

variable {N : Nat}

theorem template (N : Nat) (x : Nat → Bool) : Template (mixed N x) (emit x) := by
  refine ⟨«scoped» N x, ?_, ?_⟩
  · intro g w z h
    change g.eval x w = some z at h
    cases g <;> simp only [Gate.eval, emit, compare, Option.map_eq_some_iff] at h ⊢ <;> grind
  · intro g
    cases g <;> simp [Creates, emit, mixed, Gate.refs, compare, seed, out, Expr.size]

def net (x : Nat → Bool) (gs : List (Gate N)) : Net (lang N) := compile Gate.refs (emit x) gs

theorem row_count (x : Nat → Bool) (gs : List (Gate N)) :
    (net x gs).rows.length = (gs.map rows).sum := by
  rw [net, compile_rows]
  simp only [Function.comp_def, size_eq]

theorem row_bound (x : Nat → Bool) (gs : List (Gate N)) :
    (net x gs).rows.length ≤ 17 * gs.length := compile_bound _ _ _ (size_le x)

theorem wiring {x} {gs : List (Gate N)} {s} (h : run x gs = some s) :
    Topo (net x gs).rows ∧ Owners (net x gs).ports ∧
    (net x gs).ports.Valid ∧ (net x gs).ports.used = s.used :=
  (template N x).wiring (run_iff_trace.mp h)

#print axioms template
#print axioms row_count
#print axioms row_bound
#print axioms wiring

end CCV.Lift.Mixed
