import CCV.NamedCursor.Complete
import CCV.LayerCursor.Depth
import CCV.LayerCursor.Lift

namespace CCV.NamedCursor
open NamedGraph Replay IndexExpr
open CCV.IndexExpr.Shape (dim)

namespace Plan
variable (P : Plan)

def bound (z : Nat) := limit (P.M z) (P.W z) (P.N z) (P.S z)
def bounded (z : Nat) := BooleanGraph.bounded (P.family z) (P.bound z)
def depthCode := 17*Roots.field P.m P.w P.n + 18 + 1 + 1 +
  LayerCursor.Depth.formula P.shape.w P.shape.n P.shape.m P.shape.cap + 1 + (P.count.log+2+1)

theorem depth_eq (z : Nat) : dim P.depthCode z = P.bound z := by
  change 17*dim (Roots.field P.m P.w P.n) z + 18 + 1 + 1 +
    (LayerCursor.Depth.formula P.shape.w P.shape.n P.shape.m P.shape.cap).eval z (fun _ => 0) + 1 +
      ((dim P.count z).log2+2+1) = _
  rw [LayerCursor.Depth.eval_formula]; rfl

def level := (Form.ofExpr P.depthCode).least (.ofExpr P.span)
def countCode := ((P.level+1) * Form.ofExpr P.span).term
def topBase := (P.level * Form.ofExpr P.span).term
def top := P.topBase.wk + P.pointer

theorem countCode_eq (z : Nat) : dim P.countCode z = (P.bounded z).size := by
  have h : dim P.countCode z = (min (dim P.depthCode z) (dim P.span z)+1)*dim P.span z :=
    ((P.level+1) * Form.ofExpr P.span).spec z (fun _ => 0)
  rw [h, P.depth_eq, P.span_eq]; rfl

theorem base_eq (z : Nat) : dim P.topBase z =
    BooleanGraph.height (P.family z) (P.bound z) * (P.family z).size := by
  have h : dim P.topBase z = min (dim P.depthCode z) (dim P.span z)*dim P.span z :=
    (P.level * Form.ofExpr P.span).spec z (fun _ => 0)
  rw [h, P.depth_eq, P.span_eq]; rfl

def rank := max P.degree (P.countCode.degree 0)
def copies := LayerCursor.Recode.lift P.complete P.span P.rank

theorem copies_size (z : Nat) : (P.bounded z).size ≤ (z+2)^P.rank := by
  rw [← P.countCode_eq]
  exact Nat.le_of_lt (P.countCode.small_of_bound 0 z (fun _ => 0) (fun i => Fin.elim0 i)
    (Nat.pow_le_pow_right (by omega) (Nat.le_max_right ..))).lt

theorem copies_inputs (z : Nat) : (P.bounded z).inputs ≤ (z+2)^P.rank := by
  rw [bounded, LayerCursor.Lift.inputs_eq]
  exact Nat.le_trans (P.inputs z) (Nat.pow_le_pow_right (by omega) (Nat.le_max_left ..))

theorem copies_gate (z i : Nat) (hi : i < (P.bounded z).size) :
    P.copies.Spec z i ((P.bounded z).gate i) := by
  have hs : 0 < (P.family z).size := by
    have ht : i < (BooleanGraph.height (P.family z) (P.bound z)+1)*(P.family z).size := hi
    exact Nat.pos_of_ne_zero fun e => by rw [e, Nat.mul_zero] at ht; omega
  have h := LayerCursor.Recode.spec P.complete P.span P.rank
    (Nat.lt_of_lt_of_le hi (P.copies_size z)) (g := (P.family z).gate (i%(P.family z).size))
  rw [P.span_eq] at h
  exact h (P.all_gates _ _ (Nat.mod_lt _ hs))

theorem net_uniform : LogUniform P.copies.gen P.bounded P.copies.exponent P.copies.budget :=
  P.copies.uniform P.rank (LayerCursor.Recode.radius_le ..) P.copies_size P.copies_inputs P.copies_gate

end Plan

namespace Packet

theorem limit_eq (m w n s : Nat) : plan.bound (pack m w n s) = limit m w n s := by
  obtain ⟨hm,hw,hn,hs⟩ := decode m w n s
  rw [Plan.bound, hm, hw, hn, hs]
  unfold limit bodyD NamedGraph.cost SeriesDag.Encoded.depthBound
  rw [Nat.min_eq_right (Nat.min_le_left (rows w n) s)]

theorem net_eq (m w n s : Nat) : plan.bounded (pack m w n s) = net m w n s := by
  rw [Plan.bounded, raw_eq, limit_eq]; rfl

def pin (m w n s : Nat) (t : Bool) := if t then result m w n s else flag m w n s

theorem pin_lt (m w n s : Nat) (t : Bool) : pin m w n s t < (net m w n s).size := by
  have h := Roots.visible m w n s t
  have hu := (BooleanGraph.pin_spec _ h.1 h.2.1).1
  cases t <;> exact hu

theorem top_eq (m w n s : Nat) (t : Bool) :
    plan.top.eval (pack m w n s) (arg (Roots.request m w n s t)) = pin m w n s t := by
  let z := pack m w n s
  let x := arg (Roots.request m w n s t)
  change plan.topBase.wk.eval z x + plan.pointer.eval z x = _
  unfold z x
  rw [Plan.wk, plan.base_eq, raw_eq, limit_eq, select]
  cases t <;> rfl

theorem net_gate (m w n s i : Nat) (hi : i < (net m w n s).size) :
    plan.copies.Spec (pack m w n s) i ((net m w n s).gate i) := by
  rw [← net_eq] at hi ⊢
  exact plan.copies_gate _ _ hi

#print axioms Plan.depth_eq
#print axioms Plan.countCode_eq
#print axioms Plan.copies_gate
#print axioms Plan.net_uniform
#print axioms top_eq
#print axioms net_gate

end Packet
end CCV.NamedCursor
