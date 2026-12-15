import CCV.IndexExpr.Shape
import CCV.MuxCursor.Frame
import CCV.MuxCursor.Select
import CCV.NamedGraph.Splice

namespace CCV.NamedCursor.Join
open Registers Replay IndexExpr TreeCursor MuxCursor NamedGraph
open CCV.IndexExpr.Shape (dim)
open CCV.MuxCursor.Plan (closed eval_closed)

variable {v z i r : Nat}

/-- Only inputs cross the splice. Both parents of an internal gate are local. -/
private def redirect (base : Expr 0) (pins : Expr 1) : GateExpr v → GateExpr v
  | .lit c => .lit c
  | .inp e =>
    let j := pins.subst (fun _ => e)
    .bin .or j j
  | .bin op l h => .bin op (closed base + l) (closed base + h)
  | .branch l h t f => .branch l h (redirect base pins t) (redirect base pins f)

private theorem eval_redirect (base : Expr 0) (pins : Expr 1) (g : GateExpr v)
    (z : Nat) (x : Bank v) :
    (redirect base pins g).eval z x =
      shift (dim base z) (fun j => pins.eval z (arg j)) (g.eval z x) := by
  induction g with
  | lit => rfl
  | inp e => rw [redirect, GateExpr.eval, GateExpr.eval, Expr.eval_subst]; rfl
  | bin op l h =>
    change Gate.bin op ((closed base).eval z x + l.eval z x) ((closed base).eval z x + h.eval z x) = _
    rw [eval_closed]; rfl
  | branch l h t f it iF =>
    rw [redirect, GateExpr.eval, it, iF, GateExpr.eval]
    split <;> rfl

/-- Refill the key once, before evaluating the original loader. The selected
    loop can subsequently overwrite any register, including its key. -/
private def adapt (base : Expr 0) (pins : Expr 1) (m : Loop v) : Loop v :=
  { m with
    load := fun j => (m.load j).subst fun k =>
      if k = m.key then .var m.key - closed base else 0
    emit := redirect base pins m.emit }

private theorem initial (base : Expr 0) (pins : Expr 1) (m : Loop v) (z i : Nat) :
    (adapt base pins m).initial z i = m.initial z (i - dim base z) := by
  funext j
  simp only [Loop.initial, adapt, Expr.eval_subst]
  apply congrArg (fun x => (m.load j).eval z x)
  funext k
  by_cases hk : k = m.key
  · subst k
    rw [ite_eq_left rfl]
    change start m.key i m.key - (closed base).eval z (start m.key i) = _
    rw [eval_closed]
    simp only [start, put_at, Plan.dim, dim]
  · rw [ite_eq_right hk]
    change 0 = start m.key _ k
    rw [start, put_away hk]

private theorem simulate (base : Expr 0) (pins : Expr 1) (r : Nat)
    {m : Loop v} {s : Nat} {g : Gate} {x : Bank v} (h : m.Returns s z g x) :
    (adapt base pins m).Returns (max r s) z
      (shift (dim base z) (fun j => pins.eval z (arg j)) g) x := by
  have fit {y : Bank v} (hy : ∀ j, y j < (z+2)^s) : ∀ j, y j < (z+2)^max r s :=
    fun j => Nat.lt_of_lt_of_le (hy j) (Nat.pow_le_pow_right (by omega) (Nat.le_max_right ..))
  induction h with
  | @done y hy stop ans =>
    refine .done (fit hy) stop ?_
    exact (eval_redirect base pins m.emit z y).trans (congrArg (shift _ _) ans)
  | more hy go _ ih => exact .more (fit hy) go ih

private def before (base : Expr 0) : Expr 1 := closed base - .idNo

private theorem before_iff (base : Expr 0) (z i : Nat) :
    0 < (before base).eval z (arg i) ↔ i < dim base z := by
  change 0 < (closed base).eval z (arg i) - i ↔ _
  rw [eval_closed]
  unfold Plan.dim dim
  omega

/-- The selector runs on the absolute address and saves its decision. -/
def program (base : Expr 0) (pins : Expr 1) (r : Nat) (a b : Code) : Code :=
  Code.select (before base) a ⟨b.arity, adapt base pins b.body, max r b.radius⟩

theorem radius_le (base : Expr 0) (pins : Expr 1) (r : Nat) (a b : Code) :
    r ≤ (program base pins r a b).radius := by
  unfold program
  refine Nat.le_trans ?_ (Code.select_right ..)
  exact Nat.le_max_left r b.radius

variable {base : Expr 0} {pins : Expr 1} {a b : Code} {L R : Dag} {wire : Nat → Nat}

theorem old_spec (hb : dim base z = L.size) (hi : i < L.size)
    (ha : a.Spec z i (L.gate i)) :
    (program base pins r a b).Spec z i ((splice L R wire).gate i) := by
  have on := (before_iff base z i).mpr (by rwa [hb])
  apply Code.select_spec
  rw [ite_eq_left on, splice, Sharing.extend_gate_old _ _ hi]
  exact ha

theorem new_spec (hb : dim base z = L.size)
    (hp : ∀ j, j < R.inputs → pins.eval z (arg j) = wire j)
    (hw : ∀ j, j < R.inputs → wire j < L.size)
    (hi : i < R.size) (hid : L.size + i < (z+2)^r) (hs : b.Spec z i (R.gate i)) :
    (program base pins r a b).Spec z (L.size + i) ((splice L R wire).gate (L.size + i)) := by
  have eq : shift L.size (fun j => pins.eval z (arg j)) (R.gate i) =
      shift L.size wire (R.gate i) := by
    cases e : R.gate i with
    | lit | bin => rfl
    | inp j => simp only [shift, hp j (R.inp_lt hi e)]
  have off : ¬ 0 < (before base).eval z (arg (L.size + i)) := by
    rw [before_iff, hb]
    exact Nat.not_lt.mpr (Nat.le_add_right ..)
  apply Code.select_spec
  rw [ite_eq_right off, splice_gate hw hi]
  refine ⟨Nat.lt_of_lt_of_le hid (Nat.pow_le_pow_right (by omega) (Nat.le_max_left ..)), ?_⟩
  change (adapt base pins b.body).Returns _ _ _ ((adapt base pins b.body).initial z (L.size + i))
  rw [initial, hb, Nat.add_sub_cancel_left]
  have h := simulate base pins r hs.2
  rw [hb, eq] at h
  exact h

#print axioms radius_le
#print axioms old_spec
#print axioms new_spec

end CCV.NamedCursor.Join
