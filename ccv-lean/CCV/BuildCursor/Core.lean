import CCV.MuxCursor.Select
import CCV.TreeCursor.Straight

namespace CCV.BuildCursor
open Sharing Replay Registers IndexExpr MuxCursor

/-- The external gate number is the sole free variable. A bus additionally
    binds its bit number, including when the bus is an intermediate output. -/
abbrev E := Expr 1
abbrev Wire := Expr 2
abbrev val (z i : Nat) (e : E) := e.eval z (arg i)
abbrev wireVal (z i : Nat) (x : Wire) (t : Nat) := x.eval z (push t (arg i))

def BusOK (z i : Nat) (x : Wire) (X : Bus) : Prop := ∀ t, wireVal z i x t = X t
def PinOK (z i : Nat) (e : E) (a : Nat) : Prop := val z i e = a
def Table {α A : Type} (z i : Nat) (R : α → A → Prop) (f : E → α) (F : Nat → A) : Prop :=
  ∀ j, R (f j) (F (val z i j))

variable {z i : Nat} {x y : Wire} {X Y : Bus}

def read (x : Wire) (t : E) : E := x.subst (Fin.cases t Expr.var)

theorem BusOK.read (h : BusOK z i x X) (t : E) :
    val z i (read x t) = X (val z i t) := by
  unfold BuildCursor.read val
  rw [Expr.eval_subst]
  refine Eq.trans ?_ (h _)
  apply congrArg (fun s => x.eval z s)
  funext j
  cases j using Fin.cases <;> rfl

/-- Precompose a symbolic bus with a bit permutation, retaining the ID. -/
def rewire (x t : Wire) : Wire := x.subst (Fin.cases t (fun j => Expr.var j.succ))

theorem BusOK.rewire (h : BusOK z i x X) (ht : BusOK z i y Y) :
    BusOK z i (rewire x y) (fun j => X (Y j)) := by
  intro j
  unfold BuildCursor.rewire wireVal
  rw [Expr.eval_subst]
  refine Eq.trans ?_ (h _)
  apply congrArg (fun s => x.eval z s)
  funext k
  cases k using Fin.cases with
  | zero => exact ht j
  | succ => rfl

theorem wk (z i t : Nat) (a : E) : wireVal z i a.wk t = val z i a :=
  a.eval_wk z (push t (arg i))

def concat (w : E) (x y : Wire) : Wire :=
  .iteLt (.var 0) w.wk x (rewire y (.var 0 - w.wk))

theorem BusOK.concat (hx : BusOK z i x X) (hy : BusOK z i y Y) (w : E) :
    BusOK z i (concat w x y) (fun j => if j < val z i w then X j else Y (j-val z i w)) := by
  have ht : BusOK z i (.var 0 - w.wk) (fun j => j-val z i w) :=
    fun j => congrArg (j - ·) (wk z i j w)
  intro j
  change (if j < wireVal z i w.wk j then wireVal z i x j else
    wireVal z i (BuildCursor.rewire y (.var 0 - w.wk)) j) = _
  rw [wk, hx j, hy.rewire ht j]

def flat (g : GateExpr 1) (r : Nat) := Code.ofPatch (TreeCursor.Patch.straight g) r

theorem flat_spec (g : GateExpr 1) {r : Nat} (hi : i < (z+2)^r) :
    (flat g r).Spec z i (g.eval z (arg i)) :=
  Code.patch_spec (TreeCursor.Patch.straight_matches ..) hi

theorem flat_le (g : GateExpr 1) (r : Nat) : r ≤ (flat g r).radius := Nat.le_max_left ..

def dispatch (j n : E) (l r : Code) : Code := Code.select (.iteLt j n 1 0) l r

theorem dispatch_spec {j n : E} {l r : Code} {g : Gate}
    (hl : val z i j < val z i n → l.Spec z i g)
    (hr : val z i n ≤ val z i j → r.Spec z i g) : (dispatch j n l r).Spec z i g := by
  apply Code.select_spec
  rw [Expr.eval]
  by_cases h : val z i j < val z i n
  · rw [ite_eq_left h]; exact hl h
  · rw [ite_eq_right h]; exact hr (Nat.le_of_not_lt h)

/-- An emitter receives the *relative* gate expression at construction time.
    The compiled code still takes the external, absolute query at run time. -/
structure Block (α : Type) where
  size : E
  out : α
  emit : E → Nat → Code

abbrev Plan (α : Type) := E → Block α

variable {α A : Type}

structure Correct (z i : Nat) (R : α → A → Prop) (a : Block α) (p : Pack A) : Prop where
  size : val z i a.size = p.size
  out : R a.out p.out
  gate : ∀ j r, i < (z+2)^r → val z i j < p.size → (a.emit j r).Spec z i (p.gate (val z i j))

def Models (z i : Nat) (R : α → A → Prop) (a : Plan α) (p : Build A) : Prop :=
  ∀ b, Correct z i R (a b) (p (val z i b))

def straight (size : E) (out : E → α) (gate : E → E → GateExpr 1) : Plan α :=
  fun b => ⟨size, out b, fun j => flat (gate b j)⟩

theorem straight_models {size : E} {out : E → α} {gate : E → E → GateExpr 1}
    {p : Build A} {R : α → A → Prop}
    (hs : ∀ b, val z i size = (p (val z i b)).size)
    (ho : ∀ b, R (out b) (p (val z i b)).out)
    (hg : ∀ b j, val z i j < (p (val z i b)).size →
      (gate b j).eval z (arg i) = (p (val z i b)).gate (val z i j)) :
    Models z i R (straight size out gate) p := by
  intro b
  refine ⟨hs b, ho b, fun j r hi hj => ?_⟩
  rw [← hg b j hj]
  exact flat_spec _ hi

#print axioms BusOK.read
#print axioms BusOK.rewire
#print axioms BusOK.concat
#print axioms straight_models

end CCV.BuildCursor
