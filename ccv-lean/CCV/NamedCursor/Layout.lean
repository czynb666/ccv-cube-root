import CCV.NamedGraph.Roots
import CCV.MuxCursor.Code

namespace CCV.NamedCursor
open IndexExpr NamedGraph Replay Registers
open CCV.IndexExpr.Shape (dim)

/-- The dimensions are functions of the read-only size parameter, never of a gate ID. -/
structure Plan where
  m : Expr 0
  w : Expr 0
  n : Expr 0
  s : Expr 0

namespace Plan

variable (P : Plan)

def M := dim P.m
def W := dim P.w
def N := dim P.n
def S := dim P.s

def first (z : Nat) := front (P.M z) (P.W z) (P.N z) (P.S z)
def middle (z : Nat) := core (P.M z) (P.W z) (P.N z) (P.S z)
def prefixDag (z : Nat) := body (P.M z) (P.W z) (P.N z) (P.S z)
def tail (z : Nat) := lastDag (channels (P.W z) (P.N z))
def family (z : Nat) := raw (P.M z) (P.W z) (P.N z) (P.S z)

def shape : IndexExpr.Shape := ⟨Roots.field P.m P.w P.n + 1, P.w + P.n, P.m, P.s⟩
def count := 2 * (P.w + P.n)
def base := Roots.frontCode P.m P.w P.n
def offset := P.base + graphSize P.shape.w P.shape.n P.shape.m P.shape.cap
def span := P.offset + (P.count + P.count + (P.count.top * 8 - 1))
def degree := max 5 (P.span.degree 0)

theorem shape_eq (z : Nat) : P.shape.family z = P.middle z := rfl
theorem count_eq (z : Nat) : dim P.count z = channels (P.W z) (P.N z) := rfl
theorem first_eq (z : Nat) : dim P.base z = (P.first z).size :=
  Roots.eval_front P.m P.w P.n z (fun _ => 0) (P.S z)

theorem offset_eq (z : Nat) : dim P.offset z = (P.prefixDag z).size := by
  change dim P.base z + (graphSize P.shape.w P.shape.n P.shape.m P.shape.cap).eval z
    (fun _ => 0) = (P.first z).size + (P.middle z).size
  rw [P.first_eq, eval_graphSize]
  rfl

theorem span_eq (z : Nat) : dim P.span z = (P.family z).size := by
  let q := channels (P.W z) (P.N z)
  change dim P.offset z + (q+q+(2^q.log2*8-1)) = (P.prefixDag z).size + (lastDag q).size
  rw [P.offset_eq, lastDag, Encoding.Circuit.dag_size, List.length_singleton, Nat.one_mul,
    Sharing.slots, Nat.add_assoc q.log2, Nat.pow_add]

theorem size (z : Nat) : (P.family z).size ≤ (z+2)^P.degree := by
  rw [← P.span_eq]
  exact Nat.le_of_lt (P.span.small_of_bound 0 z (fun _ => 0) (fun j => Fin.elim0 j)
    (Nat.pow_le_pow_right (by omega) (Nat.le_max_right ..))).lt

theorem inputs (z : Nat) : (P.family z).inputs ≤ (z+2)^P.degree := by
  refine Nat.le_trans ?_ (P.size z)
  change tape (P.M z) (P.W z) (P.N z) ≤ (P.first z).size + (P.middle z).size + (P.tail z).size
  rw [first, front, Encoding.Circuit.dag_size]
  exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))

def connect (z : Nat) := pin (P.M z) (P.W z) (P.N z)
def bridge (z : Nat) := feed (P.M z) (P.W z) (P.N z) (P.S z)

def tap (j : Expr 1) :=
  let u := (Roots.depthSlots P.m P.w P.n).wk
  (Roots.lengthCode P.m P.w P.n).wk + j*u + (u-1)

def contact := P.tap Expr.idNo

def route : Expr 1 :=
  let j := Expr.idNo
  let a := (Roots.inputCount P.m P.w P.n).wk
  .iteLt j P.count.wk (P.tap (a+1+j)) (P.base.wk + valuePin P.shape.w.wk P.shape.n.wk
    P.shape.m.wk P.shape.cap.wk (j-P.count.wk))

theorem wk (e : Expr 0) (z i : Nat) : e.wk.eval z (arg i) = dim e z := by
  rw [Expr.eval_wk]
  exact congrArg (fun x => e.eval z x) (funext fun j => Fin.elim0 j)

theorem tap_eq (j : Expr 1) (z i : Nat) :
    (P.tap j).eval z (arg i) = P.connect z (j.eval z (arg i)) := by
  let u := Roots.depthSlots P.m P.w P.n
  change (Roots.lengthCode P.m P.w P.n).wk.eval z (arg i) + j.eval z (arg i) *
    u.wk.eval z (arg i) + (u.wk.eval z (arg i)-1) = _
  rw [wk, wk, show dim u z = Sharing.slots (height (P.M z) (P.W z) (P.N z)) from
    Roots.eval_slots P.m P.w P.n z (fun _ => 0)]
  rfl

theorem contact_eq (z i : Nat) : P.contact.eval z (arg i) = P.connect z i :=
  P.tap_eq Expr.idNo z i

theorem route_eq (z i : Nat) : P.route.eval z (arg i) = P.bridge z i := by
  rw [route, Expr.eval, P.tap_eq, wk, P.count_eq]
  change (if i < channels (P.W z) (P.N z) then
      P.connect z ((Roots.inputCount P.m P.w P.n).wk.eval z (arg i)+1+i)
    else P.base.wk.eval z (arg i) + (valuePin P.shape.w.wk P.shape.n.wk P.shape.m.wk
      P.shape.cap.wk (Expr.idNo-P.count.wk)).eval z (arg i)) = _
  rw [wk, wk, P.first_eq, eval_values, wk, wk, wk, wk]
  have sub : (Expr.idNo - P.count.wk).eval z (arg i) = i - channels (P.W z) (P.N z) := by
    change i - P.count.wk.eval z (arg i) = _
    rw [wk, P.count_eq]
  rw [sub]
  rfl

theorem connect_lt (z i : Nat) (h : i < lanes (P.M z) (P.W z) (P.N z)) :
    P.connect z i < (P.first z).size :=
  (front_spec (m := P.M z) (w := P.W z) (n := P.N z) ⟨fun _ => false⟩ (P.S z) h).1

theorem middle_inputs (z : Nat) : (P.middle z).inputs = dataLen (P.M z) (P.W z) (P.N z) :=
  (SeriesDag.Encoded.graph_size (bits (P.M z) (P.W z) (P.N z)) (rows (P.W z) (P.N z))
    (P.M z) (P.S z)).1

theorem contact_lt (z i : Nat) (h : i < (P.middle z).inputs) : P.connect z i < (P.first z).size := by
  rw [P.middle_inputs] at h
  exact P.connect_lt z i (by unfold lanes; omega)

theorem route_lt (z i : Nat) (h : i < (P.tail z).inputs) : P.bridge z i < (P.prefixDag z).size := by
  change i < channels (P.W z) (P.N z) + channels (P.W z) (P.N z) at h
  change _ < (P.first z).size + (P.middle z).size
  unfold bridge feed
  split
  · exact Nat.lt_of_lt_of_le (P.connect_lt z _ (by unfold lanes; omega)) (Nat.le_add_right ..)
  · exact Nat.add_lt_add_left (port_bound (P.M z) (P.W z) (P.N z) (P.S z) _
      (by unfold channels at *; omega)).1 _

#print axioms span_eq
#print axioms size
#print axioms contact_eq
#print axioms route_eq
#print axioms route_lt

end Plan
end CCV.NamedCursor
