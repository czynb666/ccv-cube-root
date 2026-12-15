import CCV.MixedDigits.SourcePort
import CCV.BuildCursor.Tree
import CCV.BuildCursor.Wiring
import CCV.BuildCursor.Uniform

namespace CCV.MixedDigits.Scale
open Sharing IndexExpr BuildCursor MixedCoefficients.Ports

variable {z i : Nat} {J : E} {m : Merge} {out : Nat → Bus}

private def aliasBit (u v : E) (bit : Wire) : Wire := .iteLt bit 1 u.wk v.wk

private def neutral (u v : E) := aliasBit u v (pin 0 0 0 (.var 0))
private def active (u v : E) (c : Bool) := aliasBit u v (pin 1 (.lit c.toNat) 0 (.var 0))

private theorem alias_eval (u v : E) (bit : Wire) (z i t : Nat) :
    wireVal z i (aliasBit u v bit) t =
      if wireVal z i bit t < 1 then val z i u else val z i v := by
  change (if wireVal z i bit t < 1 then wireVal z i u.wk t else wireVal z i v.wk t) = _
  rw [wk, wk]

private theorem neutral_ok (u v : E) :
    BusOK z i (neutral u v) (treeUnit (val z i u) (val z i v) 0) := by
  intro t
  rw [neutral, alias_eval]
  change (if (if t < 1 then 1 else 0) < 1 then _ else _) = _
  cases t <;> rfl

private def activeBus (u v : Nat) (c : Bool) : Bus :=
  treeLow 4 u (fun t => if t = 0 then (if c then v else u) else treeUnit u v 3 t)

private theorem active_ok (u v : E) (c : Bool) :
    BusOK z i (active u v c) (activeBus (val z i u) (val z i v) c) := by
  intro t
  rw [active, alias_eval]
  change (if (if t < 1 then c.toNat else if t < 3 then 0 else if t < 4 then 1 else 0) < 1
    then _ else _) = _
  by_cases h : t < 4
  · have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> cases c <;> rfl
  · rw [ite_eq_right (by omega : ¬ t < 1), ite_eq_right (by omega : ¬ t < 3), ite_eq_right h,
      ite_eq_left Nat.zero_lt_one]
    exact (ite_eq_right h).symm

def capacity (J : E) := (2 * (4*J+1)).top * 2

theorem capacity_eval (J : E) (z i : Nat) :
    val z i (capacity J) = 2^Words.scaleHeight (val z i J) := by
  rw [Words.scaleHeight, Nat.pow_succ]
  rfl

/-- Allocate only the two shared literals, never a table of long power digits. -/
def treePlan (m : Merge) (J : E) (c : Bool) : Plan Wire :=
  chain (BuildCursor.literal false) fun u => chain (BuildCursor.literal true) fun v =>
    m.tree (capacity J) J (neutral u v) (fun _ => active u v c)

def Compatible (z i : Nat) (J : E) (m : Merge) (out : Nat → Bus) :=
  m.Law z i (timesB (Words.scaleHeight (val z i J)) (width (val z i J))) out

theorem tree_models (c : Bool) (hm : Compatible z i J m out) :
    Models z i (BusOK z i) (treePlan m J c) (scalePowerB (val z i J) c) := by
  unfold treePlan scalePowerB prodLitsB
  apply (literal_models z i false).chain
  intro u U hu
  apply (literal_models z i true).chain
  intro v V hv
  unfold PinOK at hu hv
  subst U V
  exact Merge.Law.tree hm (capacity_eval J z i) J (neutral_ok u v)
    (F := fun _ => activeBus (val z i u) (val z i v) c) (fun _ => active_ok u v c)

def powerPlan (m : Merge) (B J : E) (c : Bool) : Plan Wire :=
  chain (treePlan m J c) (low (B+2) (4*J+1))

theorem power_models (B : E) (c : Bool) (hm : Compatible z i J m out) :
    Models z i (BusOK z i) (powerPlan m B J c) (powerB (val z i B) (val z i J) c) :=
  (tree_models c hm).chain fun _ _ hx => low_models (B+2) (4*J+1) hx

def pairPlan (m : Merge) (B J : E) : Plan (Wire × Wire) :=
  together (powerPlan m B J true) (powerPlan m B J false)

def PortOK (z i : Nat) (a : Wire × Wire) (p : MixedClear.Port) :=
  BusOK z i a.1 p.num ∧ BusOK z i a.2 p.den

theorem pair_models (B : E) (hm : Compatible z i J m out) :
    Models z i (PortOK z i) (pairPlan m B J) (scaleB (val z i B) (val z i J)) := by
  unfold pairPlan together scaleB pairB
  apply (power_models B true hm).chain
  intro _ _ hx
  apply (power_models B false hm).chain
  intro _ _ hy
  exact skip_models ⟨hx, hy⟩

end CCV.MixedDigits.Scale
