import CCV.TreeCursor.Twig

namespace CCV.TreeCursor.Twig
open Registers Sharing IndexExpr

variable {v : Nat}

/-- The decomposition is syntactic. In particular, it fixes the order of
    the leaves of the layout tree, not only its Boolean value. -/
def Leaves (z : Nat) (x : Bank v) (a : Layers) (t len : Nat) (e : Words.Expr)
    (code : Expr v → Code v) : Prop :=
  ∃ f : Nat → Words.Expr, e = Encoding.anyTree len f ∧ ∀ off : Expr v,
    Tracks z x (a.wire a.inputs id) (Encoding.Circuit.clip (a.count t) (f (off.eval z x)))
      (code off)

private theorem middle_eq (w n m cap t p q : Nat) (ht : 0 < t) (hh : t ≤ Encoding.height w n m) :
    RowLayout.schedule w n m cap t p q =
      RowLayout.compose (2*n) (RowLayout.prev w n m (t-1)) p q := by
  cases t with
  | zero => omega
  | succ t => simp only [RowLayout.schedule, ite_eq_left (show t < Encoding.height w n m from hh),
      Nat.add_sub_cancel]

theorem middle_leaves (w n m t p q : Expr v) (z : Nat) (x : Bank v) (cap : Nat)
    (ht : 0 < t.eval z x)
    (hh : t.eval z x ≤ Encoding.height (w.eval z x) (n.eval z x) (m.eval z x)) :
    let W := w.eval z x
    let N := n.eval z x
    let M := m.eval z x
    let T := t.eval z x
    Leaves z x (RowLayout.plan W N M cap) T (2*N)
      (RowLayout.schedule W N M cap T (p.eval z x) (q.eval z x)) (compose w n m t p q) := by
  intro W N M T
  let u := RowLayout.prev W N M (T-1)
  refine ⟨fun r => .and (u (p.eval z x) r) (u r (q.eval z x)), middle_eq _ _ _ _ _ _ _ ht hh, ?_⟩
  intro off cells base j h hc
  exact eval_compose w n m t p q off cells base j z x hc (RowLayout.schedule W N M cap)

private theorem port_eq (w n m cap t p q : Nat) (ht : t = Encoding.height w n m + 2) (hp : p < 2*n) :
    RowLayout.schedule w n m cap t (11*n+p) q =
      RowLayout.portExpr n (RowLayout.prev w n m (t-1)) p q := by
  subst t
  simp only [RowLayout.schedule, Nat.not_succ_lt_self, Nat.succ_ne_self, ite_false,
    RowLayout.display, ite_eq_right (show ¬ 11*n+p < 11*n by omega),
    ite_eq_left (Nat.add_lt_add_left hp (11*n)), Nat.add_sub_cancel_left]
  rfl

theorem port_leaves (w n m t p q : Expr v) (z : Nat) (x : Bank v) (cap : Nat)
    (ht : t.eval z x = Encoding.height (w.eval z x) (n.eval z x) (m.eval z x) + 2)
    (hp : p.eval z x < 2*n.eval z x) :
    let W := w.eval z x
    let N := n.eval z x
    let M := m.eval z x
    let T := t.eval z x
    Leaves z x (RowLayout.plan W N M cap) T (11*N)
      (RowLayout.schedule W N M cap T (11*N+p.eval z x) (q.eval z x)) (port w n m t p q) := by
  intro W N M T
  let u := RowLayout.prev W N M (T-1)
  refine ⟨fun r => .and (u (p.eval z x) r) (.lit (RowLayout.optionBit (q.eval z x) (some r))),
    port_eq _ _ _ _ _ _ _ ht hp, ?_⟩
  intro off cells base j h hc
  exact eval_port w n m t p q off cells base j z x hc (RowLayout.schedule W N M cap)

#print axioms middle_leaves
#print axioms port_leaves

end CCV.TreeCursor.Twig
