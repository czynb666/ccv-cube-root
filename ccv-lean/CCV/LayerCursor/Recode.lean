import CCV.BooleanGraph
import CCV.IndexExpr.Shape
import CCV.MuxCursor.Code
import CCV.MuxCursor.Frame

namespace CCV.LayerCursor.Recode
open Registers Replay IndexExpr MuxCursor
open TreeCursor (Loop)
open MuxCursor.Plan (closed eval_closed)

variable {v : Nat}

/-- Register zero holds the layer. Only binary gates acquire a layer offset. -/
private def emit (e : Expr 0) : GateExpr v → GateExpr (v+1)
  | .lit b => .lit b
  | .inp j => .inp j.wk
  | .bin op l r =>
    let base := (Expr.var (0 : Fin (v+1)) - 1) * closed e
    .branch (.var 0) 1 (.lit false) (.bin op (base + l.wk) (base + r.wk))
  | .branch l r a b => .branch l.wk r.wk (emit e a) (emit e b)

private theorem eval_emit (e : Expr 0) (g : GateExpr v) (z t : Nat) (x : Bank v) :
    (emit e g).eval z (push t x) = BooleanGraph.copy (Shape.dim e z) t (g.eval z x) := by
  have wk (a : Expr v) : a.wk.eval z (push t x) = a.eval z x := a.eval_wk z _
  induction g with
  | lit => rfl
  | inp j => rw [emit, GateExpr.eval, wk]; rfl
  | bin op l r =>
    change (if t < 1 then Gate.lit false else
      .bin op ((t-1) * (closed e).eval z (push t x) + l.wk.eval z (push t x))
        ((t-1) * (closed e).eval z (push t x) + r.wk.eval z (push t x))) = _
    rw [eval_closed, wk, wk]
    cases t <;> rfl
  | branch l r a b ia ib =>
    rw [emit, GateExpr.eval, wk, wk, ia, ib, GateExpr.eval]
    split <;> rfl

/-- Split the absolute ID once, before the original loop can overwrite its key. -/
private def body (a : Loop v) (e : Expr 0) : Loop (v+1) where
  key := 0
  load := Fin.cases (.var 0 / closed e) fun j =>
    (a.load j).subst fun u => if u = a.key then .var 0 % closed e else 0
  test := a.test.wk
  step := Fin.cases (.var 0) fun j => (a.step j).wk
  emit := emit e a.emit

private theorem initial (a : Loop v) (e : Expr 0) (z i : Nat) :
    (body a e).initial z i = push (i / Shape.dim e z) (a.initial z (i % Shape.dim e z)) := by
  let s := start (0 : Fin (v+1)) i
  have key : s 0 = i := put_at ..
  funext j
  cases j using Fin.cases with
  | zero =>
    change s 0 / (closed e).eval z s = i / Shape.dim e z
    rw [key, eval_closed]; rfl
  | succ j =>
    change ((a.load j).subst fun u => if u = a.key then .var 0 % closed e else 0).eval z s =
      (a.load j).eval z (start a.key (i % Shape.dim e z))
    rw [Expr.eval_subst]
    apply congrArg (fun x => (a.load j).eval z x)
    funext u
    unfold start put
    by_cases h : u = a.key
    · rw [ite_eq_left h, ite_eq_left h]
      change s 0 % (closed e).eval z s = _
      rw [key, eval_closed]; rfl
    · rw [ite_eq_right h, ite_eq_right h]; rfl

private theorem advance (a : Loop v) (e : Expr 0) (z t : Nat) (x : Bank v) :
    (body a e).advance z (push t x) = push t (a.advance z x) := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j => exact (a.step j).eval_wk z (push t x)

private theorem simulate {a : Loop v} (e : Expr 0) {z t r R : Nat} {x : Bank v} {g : Gate}
    (hr : r ≤ R) (ht : t < (z+2)^R) (ok : a.Returns r z g x) :
    (body a e).Returns R z (BooleanGraph.copy (Shape.dim e z) t g) (push t x) := by
  have fit {u : Bank v} (hu : ∀ j, u j < (z+2)^r) : ∀ j, push t u j < (z+2)^R := by
    intro j
    cases j using Fin.cases with
    | zero => exact ht
    | succ j => exact Nat.lt_of_lt_of_le (hu j) (Nat.pow_le_pow_right (by omega) hr)
  have test (u : Bank v) : (body a e).test.eval z (push t u) = a.test.eval z u :=
    a.test.eval_wk z (push t u)
  induction ok with
  | @done u hu stop answer =>
    refine .done (fit hu) ((test u).trans stop) ?_
    rw [← answer]
    exact eval_emit e a.emit z t u
  | @more u hu go _ ih =>
    refine .more (fit hu) (by rwa [test]) ?_
    rw [advance]
    exact ih

def lift (a : Code) (e : Expr 0) (r : Nat) : Code :=
  ⟨a.arity + 1, body a.body e, max r a.radius⟩

variable (a : Code) (e : Expr 0) (r : Nat)

theorem radius_le : r ≤ (lift a e r).radius := Nat.le_max_left ..

theorem spec {z i : Nat} {g : Gate} (hi : i < (z+2)^r)
    (ha : a.Spec z (i % Shape.dim e z) g) :
    (lift a e r).Spec z i (BooleanGraph.copy (Shape.dim e z) (i / Shape.dim e z) g) := by
  have bound := Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) (radius_le a e r))
  refine ⟨bound, ?_⟩
  change (body a.body e).Returns _ _ _ ((body a.body e).initial z i)
  rw [initial]
  exact simulate e (Nat.le_max_right ..) (Nat.lt_of_le_of_lt (Nat.div_le_self ..) bound) ha.2

#print axioms radius_le
#print axioms spec

end CCV.LayerCursor.Recode
