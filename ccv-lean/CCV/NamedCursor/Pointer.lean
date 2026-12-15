import CCV.NamedCursor.Packet
import CCV.NamedCursor.Clip
import CCV.NamedCursor.Boot

namespace CCV.NamedCursor
open Replay IndexExpr NamedGraph Generator

namespace Plan

variable (P : Plan)

/-- Only the radix of the original Roots.selector changes when the parameter
    is not the raw tape length. The request itself stays in the old format. -/
def pointer : Expr 1 :=
  let b := (Roots.lengthCode P.m P.w P.n).wk + 2
  let a := Expr.idNo / 2
  Roots.choose (a/b/b/b) (a/b/b%b) (a/b%b) (a%b) (Expr.idNo%2)

private theorem choice (m w n s t : Expr 1) (z i : Nat) :
    (Roots.choose m w n s t).eval z (arg i) =
      if t.eval z (arg i) < 1 then ok (m.eval z (arg i)) (w.eval z (arg i)) (n.eval z (arg i))
      else rawPin (m.eval z (arg i)) (w.eval z (arg i)) (n.eval z (arg i)) (s.eval z (arg i)) := by
  rw [Roots.choose, Expr.eval, Roots.eval_flag, Roots.eval_value]
  rfl

theorem pointer_eq (z i : Nat) : P.pointer.eval z (arg i) =
    Roots.selector.eval (tape (P.M z) (P.W z) (P.N z)) (arg i) := by
  rw [pointer, Roots.selector, choice, choice]
  let val := fun b : Nat => if i%2 < 1 then ok (i/2/b/b/b) (i/2/b/b%b) (i/2/b%b)
    else rawPin (i/2/b/b/b) (i/2/b/b%b) (i/2/b%b) (i/2%b)
  change val ((Roots.lengthCode P.m P.w P.n).wk.eval z (arg i)+2) = val (tape (P.M z) (P.W z) (P.N z)+2)
  rw [wk]; rfl

end Plan

namespace Packet

theorem raw_eq (m w n s : Nat) : plan.family (pack m w n s) = raw m w n s := by
  obtain ⟨hm,hw,hn,hs⟩ := decode m w n s
  rw [Plan.family, hm, hw, hn, hs, Clip.raw_eq]

theorem select (m w n s : Nat) (t : Bool) :
    plan.pointer.eval (pack m w n s) (arg (Roots.request m w n s t)) = Roots.address m w n s t := by
  obtain ⟨hm,hw,hn,_⟩ := decode m w n s
  rw [Plan.pointer_eq, hm, hw, hn, Roots.selector_eq]

theorem request_lt (m w n s : Nat) (t : Bool) :
    Roots.request m w n s t < (pack m w n s + 2)^plan.degree := by
  refine Nat.lt_of_lt_of_le (Roots.request_lt m w n s t) ?_
  exact Nat.le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right (length_le m w n s) _) _)
    (Nat.pow_le_pow_right (by omega) (Nat.le_max_left ..))

def width (a : MuxCursor.Code) := Bootstrap.width a plan.pointer plan.degree
def cost (a : MuxCursor.Code) := Bootstrap.coefficient a plan.pointer plan.degree 6 1

theorem budget (a : MuxCursor.Code) (m w n s : Nat) :
    9 * Bootstrap.work a plan.pointer plan.degree (pack m w n s) (limit m w n s) + 16 ≤
      cost a * Capacity.blocks s * sizeBits (tape m w n)^3 :=
  Bootstrap.work_le_of_bits a plan.pointer plan.degree s (short m w n s) (Nat.le_of_eq (Nat.one_mul _).symm)

/-- One run certifies both the actual observed bit and its historical work-tape cost. -/
def Observed (a : MuxCursor.Code) (m w n s : Nat) (t : Bool) (xs : List Bool) (v : Bool) : Prop :=
  let z := pack m w n s
  let W := width a z
  let init := Boot.start plan.pointer.pin.gen a.gen (parameter z) (word W (Roots.request m w n s t))
  ∃ u, Run.iter (Boot.next (parameter z) xs) init u =
      some (.eval (final a.gen (word W (Roots.address m w n s t)) v)) ∧
    Run.peak (Boot.next (parameter z) xs) Boot.live init u ≤
      Bootstrap.work a plan.pointer plan.degree z (limit m w n s) ∧
    Boot.workspace (parameter z) xs init u ≤ cost a * Capacity.blocks s * sizeBits (tape m w n)^3

#print axioms raw_eq
#print axioms select
#print axioms request_lt
#print axioms budget

end Packet
end CCV.NamedCursor
