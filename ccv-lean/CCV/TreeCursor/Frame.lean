import CCV.TreeCursor.Loop
import CCV.IndexExpr.Subst
import CCV.Sharing.Cursor

namespace CCV.TreeCursor
open Registers Replay Sharing IndexExpr

/-- The leaf circuit sees the original ID, interval length and offset,
    remaining slots, absolute block start and relative slot, in that order.
    Non-tree IDs (e.g. the input prefix) can bypass the descent. -/
structure Patch where
  conj : Bool
  len : Expr 1
  cells : Expr 1
  base : Expr 1
  pos : Expr 1
  leaf : GateExpr 6
  bypass : Expr 1 := 0
  direct : GateExpr 6 := .lit false

namespace Patch

def frame {α : Type} (i m off cells b j : α) (a : Fin 6) : α :=
  match a.val with
  | 0 => i
  | 1 => m
  | 2 => off
  | 3 => cells
  | 4 => b
  | _ => j

def lift (e : Expr 1) : Expr 6 := e.rename (fun _ => 0)

theorem eval_lift (e : Expr 1) (n : Nat) (x : Bank 6) :
    (lift e).eval n x = e.eval n (arg (x 0)) := e.eval_rename _ _ _ _ (fun _ => rfl)

private theorem eval_frame (n : Nat) (x : Bank 6) (i m off cells b j : Expr 6) :
    (fun a => (frame i m off cells b j a).eval n x) =
      frame (i.eval n x) (m.eval n x) (off.eval n x) (cells.eval n x) (b.eval n x) (j.eval n x) := by
  funext a
  unfold frame
  split <;> rfl

variable (p : Patch)

def load : Fin 6 → Expr 6 := frame (.var 0) (lift p.len) 0 (lift p.cells) (lift p.base) (lift p.pos)

def test : Expr 6 := .iteLt 0 (lift p.bypass) 0
  (.iteLt 1 (.var 1) (.iteLt (.var 5) (Expr.var 3 - 1) 1 0) 0)

/-- Slots split evenly after removing the root; leaves need not. -/
def descend : Fin 6 → Expr 6 :=
  let m : Expr 6 := .var 1
  let off : Expr 6 := .var 2
  let half := (Expr.var 3 : Expr 6) / 2
  let b : Expr 6 := .var 4
  let j : Expr 6 := .var 5
  frame (.var 0) (.iteLt j half (m/2) (m-m/2)) (.iteLt j half off (off+m/2))
    half (.iteLt j half b (b+half)) (.iteLt j half j (j-half))

def emit : GateExpr 6 :=
  let cells : Expr 6 := .var 3
  let b : Expr 6 := .var 4
  let j : Expr 6 := .var 5
  let m : Expr 6 := .var 1
  let empty := GateExpr.branch j (cells-1) (.lit false) (.lit p.conj)
  let inner := GateExpr.bin (if p.conj then .and else .or) (b+(cells/2-1)) (b+cells/2+(cells/2-1))
  .branch 0 (lift p.bypass) p.direct <|
    .branch m 1 empty <| .branch m 2 p.leaf <| .branch cells 2 (.lit false) inner

def machine : Loop 6 := ⟨0, p.load, p.test, descend, p.emit⟩

def startFrame (n i : Nat) : Bank 6 := frame i (p.len.eval n (arg i)) 0
  (p.cells.eval n (arg i)) (p.base.eval n (arg i)) (p.pos.eval n (arg i))

theorem initial (n i : Nat) : p.machine.initial n i = p.startFrame n i := by
  unfold Loop.initial machine load
  rw [eval_frame, eval_lift, eval_lift, eval_lift, eval_lift]
  rfl

theorem test_eq (n i m off cells b j : Nat) :
    p.machine.test.eval n (frame i m off cells b j) =
      if 0 < p.bypass.eval n (arg i) then 0 else
      if 1 < m then (if j < cells-1 then 1 else 0) else 0 := by
  change (if 0 < (lift p.bypass).eval n (frame i m off cells b j) then 0 else
    if 1 < m then (if j < cells-1 then 1 else 0) else 0) = _
  rw [eval_lift]
  rfl

theorem emit_eq (n i m off cells b j : Nat) :
    p.machine.emit.eval n (frame i m off cells b j) =
      if 0 < p.bypass.eval n (arg i) then p.direct.eval n (frame i m off cells b j) else
      if m < 1 then (if j < cells-1 then .lit false else .lit p.conj) else
      if m < 2 then p.leaf.eval n (frame i m off cells b j) else
      if cells < 2 then .lit false else
        .bin (if p.conj then .and else .or) (b+(cells/2-1)) (b+cells/2+(cells/2-1)) := by
  unfold machine emit
  rw [GateExpr.eval, eval_lift]
  rfl

theorem advance_eq (n i m off cells b j : Nat) :
    p.machine.advance n (frame i m off cells b j) =
      frame i (if j < cells/2 then m/2 else m-m/2) (if j < cells/2 then off else off+m/2)
        (cells/2) (if j < cells/2 then b else b+cells/2) (if j < cells/2 then j else j-cells/2) := by
  unfold Loop.advance machine descend
  rw [eval_frame]
  rfl

/-- The sum of the five mutable fields never increases. This one expression
    bounds *all* visited states, not just the initial and terminal values. -/
def envelope : Expr 1 := Expr.idNo + p.len + p.cells + p.base + p.pos
def radius (r : Nat) := max r (p.envelope.degree r)

theorem bound {r n i : Nat} (hi : i < (n+2)^r) :
    i + p.len.eval n (arg i) + p.cells.eval n (arg i) + p.base.eval n (arg i) +
      p.pos.eval n (arg i) < (n+2)^(p.radius r) :=
  (p.envelope.small_of_bound r n (arg i) (fun _ => hi)
    (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))).lt

theorem frame_bound {i m off cells b j B : Nat} (h : i+m+off+cells+b+j < B) :
    ∀ a, frame i m off cells b j a < B := by
  intro a
  unfold frame
  split <;> omega

#print axioms initial
#print axioms advance_eq
#print axioms bound

end Patch
end CCV.TreeCursor
