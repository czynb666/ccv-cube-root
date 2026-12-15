import CCV.LayerCursor.Machine
import CCV.LayerCursor.Packed

namespace CCV.LayerCursor.Packed
open IndexExpr Replay RowLayout

/-- Split the old `IndexExpr.Port` format into a query-independent size
    code and the small varying part. Both functions are index programs. -/
def sizePart : Expr 1 := (Expr.param + 2).powC 5 + Expr.idNo / ((.param + 2) * 3)
def portPart : Expr 1 := Expr.idNo % ((.param + 2) * 3)

variable {n : Nat} {q : Port}

theorem split_request (w m cap : Nat) (hq : q.Valid n) :
    let L := inputs w n m
    let r := q.request w n m cap
    sizePart.eval L (arg r) = encode w n m cap ∧ portPart.eval L (arg r) = Address.request q := by
  intro L r
  let b := L+2
  let x := ((field w n*b+n)*b+m)*b+min n cap
  have he : encode w n m cap = b^5 + x := by
    simp only [encode, pack, b, L, x, Nat.add_mul, Nat.pow_succ, Nat.pow_zero, Nat.one_mul,
      Nat.add_assoc]
  have hr : r = x*(b*3) + Address.request q := by
    change (x*b+q.number)*3+q.tag = _
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    rfl
  have hp := (Port.digits (cap := cap) w m hq).2.2.2.2
  obtain ⟨hx, hu⟩ := Sharing.lane_unpack x (Sharing.lane_bound hp q.tag_lt)
  have pow := Expr.eval_powC (Expr.param + 2) L (arg r) 5
  change ((Expr.param + 2).powC 5).eval L (arg r) + r/(b*3) = _ ∧ r%(b*3) = _
  rw [pow]
  change b^5 + r/(b*3) = _ ∧ r%(b*3) = _
  change (x*(b*3)+Address.request q)/(b*3) = x at hx
  change (x*(b*3)+Address.request q)%(b*3) = Address.request q at hu
  rw [hr, hx, hu, he]
  exact ⟨rfl, rfl⟩

theorem split_runs (w m cap : Nat) (hq : q.Valid n) :
    let L := inputs w n m
    let r := q.request w n m cap
    sizePart.Returns 7 L r (encode w n m cap) ∧ portPart.Returns 7 L r (Address.request q) := by
  intro L r
  have hi := Port.request_lt w m cap hq
  obtain ⟨hz, hu⟩ := split_request w m cap hq
  rw [← hz, ← hu]
  exact ⟨sizePart.returns 7 hi, portPart.returns 7 hi⟩

/-- On the old request the two address expressions agree after applying
    the actual graph's last-layer offset. -/
theorem selector_eq (w m cap : Nat) (hq : q.Valid n) :
    let L := inputs w n m
    let x := arg (q.request w n m cap)
    (Address.selector shape (depthExpr shape)).eval (sizePart.eval L x) (arg (portPart.eval L x)) =
      BooleanGraph.out w n m cap (Port.selector.eval L x) := by
  obtain ⟨hz, hu⟩ := split_request w m cap hq
  have h := represents w n m cap
  dsimp only
  rw [hz, hu, Address.eval_selector, h.graph, h.depth_eq, h.address, Port.eval_selector w m cap hq]
  rfl

#print axioms split_request
#print axioms split_runs
#print axioms selector_eq

end CCV.LayerCursor.Packed
