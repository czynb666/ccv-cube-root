import CCV.Lift.Bridge
import CCV.Lift.ScalarTemplates

namespace CCV.Lift.Scalar

open CCV.Model

theorem template (x : Nat → Bool) : Template (boolean x) (emit x) := by
  refine ⟨«scoped» x, ?_, ?_⟩
  · intro g w z h
    change g.eval x w = some z at h
    cases g <;> simp only [BGate.eval, emit, Option.map_eq_some_iff] at h ⊢ <;> grind
  · intro g
    cases g <;> simp [Creates, emit, boolean, BGate.refs, meetExpr, joinExpr, Expr.size]

def net (x : Nat → Bool) (gs : List BGate) : Net lang := compile BGate.refs (emit x) gs

def unaryRow : BGate → Bool
  | .input _ | .const _ | .neg _ => true
  | _ => false

theorem row_count (x : Nat → Bool) (gs : List BGate) :
    (net x gs).rows.length = gs.countP unaryRow + 11 * gs.countP BGate.isCmp := by
  rw [net, compile_rows]
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, ih,
      List.countP_cons, size_eq]
    cases g <;> simp [BGate.isCmp, unaryRow] <;> omega

theorem row_bound (x : Nat → Bool) (gs : List BGate) : (net x gs).rows.length ≤ 11 * gs.length :=
  compile_bound _ _ _ (size_le x)

theorem wiring {x gs s} (h : bRun x gs = some s) :
    Topo (net x gs).rows ∧ Owners (net x gs).ports ∧
    (net x gs).ports.Valid ∧ (net x gs).ports.used = s.used :=
  (template x).wiring (bRun_iff_trace.mp h)

/-- The comparator reuses both rows, once in the left subtree and once in
the right. Its two low sources are included in the eleven-row cost. -/
def comparator (k i j : Nat) : List (Row lang) :=
  [.un () i, .un () j, .bin () k (k+1), .un () (k+2), .src false,
   .bin () (k+3) (k+4), .bin () i j, .un () (k+6), .src false,
   .bin () (k+7) (k+8), .un () (k+9)]

theorem comparator_rows (x : Nat → Bool) (gs : List BGate) {p q i j : Nat}
    (hp : (net x gs).ports.out p = some i) (hq : (net x gs).ports.out q = some j) :
    let n := net x gs
    let m := net x (gs ++ [.cmp p q])
    m.rows = n.rows ++ comparator n.rows.length i j ∧
    m.ports.used = n.ports.used ++ [p,q] ∧
    m.ports.out (2 * gs.length) = some (n.rows.length + 5) ∧
    m.ports.out (2 * gs.length + 1) = some (n.rows.length + 10) := by
  unfold net at *
  simp [compile_snoc, Net.append, Block.flatten, appendOne, emit, BGate.refs, meetExpr,
    joinExpr, Expr.flatten, hp, hq, comparator, compile_time, Store.push]

#print axioms template
#print axioms row_count
#print axioms row_bound
#print axioms wiring
#print axioms comparator_rows

end CCV.Lift.Scalar
