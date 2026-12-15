import CCV.RowCursor.RowProbe
import CCV.TreeCursor.Twig

namespace CCV.RowCursor
open Registers IndexExpr TreeCursor

variable {v : Nat}

private def lookupParent (w n m t a : Expr v) (body : Term (v+1)) : Term v :=
  let base := Twig.offset w n m t
  .any (11*n) (.and (.var (base.wk + Rows.index n.wk a.wk (.var 0))) body)

private theorem eval_lookupParent (w n m t a : Expr v) (body : Term (v+1)) (z : Nat) (x : Bank v) :
    (lookupParent w n m t a body).eval z x = RowLayout.Rows.lookup (n.eval z x)
      (RowLayout.prev (w.eval z x) (n.eval z x) (m.eval z x) (t.eval z x) (a.eval z x))
      (fun r => body.eval z (push r x)) := by
  rw [lookupParent, Term.eval_any, RowLayout.Rows.lookup]
  refine congrArg (Encoding.anyTree (11*n.eval z x)) (funext fun r => ?_)
  change Words.Expr.and (.var ((Twig.offset w n m t).wk.eval z (push r x) +
    (Rows.index n.wk a.wk (.var 0)).eval z (push r x))) (body.eval z (push r x)) = _
  rw [Expr.eval_wk, Twig.eval_offset, Rows.eval_index, Expr.eval_wk, Expr.eval_wk]
  rfl

/-- The two source rows and every internal address occupy their original slots. -/
private def cmpProbe (k i M q a b : Expr v) : Term v :=
  probe k i M q [.inv a, .inv b, .avg k (k+1), .inv (k+2), .src false,
    .avg (k+3) (k+4), .avg a b, .inv (k+6), .src false, .avg (k+7) (k+8), .inv (k+9)]

private theorem eval_cmpProbe (k i M q a b : Expr v) (z : Nat) (x : Bank v) :
    (cmpProbe k i M q a b).eval z x = .lit (observeRow (k.eval z x) (i.eval z x)
      (M.eval z x) (q.eval z x) (Lift.Scalar.comparator (k.eval z x) (a.eval z x) (b.eval z x))) := by
  rw [cmpProbe, eval_probe]
  rfl

private theorem eval_wk_push (e : Expr v) (z r : Nat) (x : Bank v) :
    e.wk.eval z (push r x) = e.eval z x := e.eval_wk z (push r x)

/-- Tags control index choices. The two input polarities and the parent masks
    are actual Boolean gates, kept in the order used by `Rows.inspect`. -/
def inspect (w n m t k i q tag a b : Expr v) : Term v :=
  let M := 11*n
  let empty := probe k i M q []
  let pos := probe k i M q [.src true]
  let neg := probe k i M q [.src false]
  let bit := Term.var (n * (3+w+w) + a)
  let input := Term.or (.and bit pos) (.and (.not bit) neg)
  let inv := lookupParent w n m t a (probe k.wk i.wk M.wk q.wk [.inv (.var 0)])
  let cmp := lookupParent w n m t a (lookupParent w.wk n.wk m.wk t.wk b.wk
    (cmpProbe k.wk.wk i.wk.wk M.wk.wk q.wk.wk (.var 1) (.var 0)))
  .iteLt tag 1 empty <|
    .iteLt tag 2 input <|
      .iteLt tag 3 (.iteLt a 1 neg pos) <|
        .iteLt tag 5 empty (.iteLt tag 6 inv cmp)

theorem eval_inspect (w n m t k i q tag a b : Expr v) (g : Model.BGate) (z : Nat) (x : Bank v)
    (ht : tag.eval z x = (Encoding.encodeRow g).tag)
    (ha : a.eval z x = (Encoding.encodeRow g).p) (hb : b.eval z x = (Encoding.encodeRow g).q) :
    (inspect w n m t k i q tag a b).eval z x = RowLayout.Rows.inspect (w.eval z x) (n.eval z x)
      (RowLayout.prev (w.eval z x) (n.eval z x) (m.eval z x) (t.eval z x)) (k.eval z x)
      (observeRow (k.eval z x) (i.eval z x) (11*n.eval z x) (q.eval z x)) g := by
  have addr : (n * (3+w+w) + a).eval z x =
      n.eval z x * Encoding.stride (w.eval z x) + a.eval z x := rfl
  cases g
  case' const c => cases c
  all_goals
    simp only [inspect, Term.eval, eval_lookupParent, eval_cmpProbe, eval_probe,
      eval_wk_push, addr, ht, ha, hb, Encoding.encodeRow]
    rfl

#print axioms eval_inspect

end CCV.RowCursor
