import CCV.TreeCursor.Lower
import CCV.IndexExpr.RowsShape
import CCV.MuxCursor.Bit

namespace CCV.MuxCursor
open Registers Replay Sharing TreeCursor IndexExpr

/-- The loader sees the absolute query. After loading, the only retained
    port information is its number. The three pins are finite expressions. -/
structure Plan where
  port : Expr 1
  count : Expr 0
  cells : Expr 1
  base : Expr 1
  pos : Expr 1
  head : Expr 7
  addr : Expr 7
  data : Expr 7

namespace Plan

def closed {v : Nat} (e : Expr 0) : Expr v := e.rename Fin.elim0
def dim (e : Expr 0) (z : Nat) := e.eval z (fun _ => 0)

theorem eval_closed {v : Nat} (e : Expr 0) (z : Nat) (x : Bank v) :
    (closed e).eval z x = dim e z := e.eval_rename _ _ _ _ (fun j => j.elim0)

def lift (e : Expr 1) : Expr 7 := e.rename (fun _ => 0)

theorem eval_lift (e : Expr 1) (z : Nat) (x : Bank 7) :
    (lift e).eval z x = e.eval z (arg (x 0)) := e.eval_rename _ _ _ _ (fun _ => rfl)

/-- Stage 0 is the presence AND, 1 the OR tree, and `r+2` the
    equality AND tree for data coordinate `r`. -/
def frame {α : Type} (p stage m off cells b j : α) (a : Fin 7) : α :=
  match a.val with
  | 0 => p
  | 1 => stage
  | 2 => m
  | 3 => off
  | 4 => cells
  | 5 => b
  | _ => j

theorem eval_frame (z : Nat) (x : Bank 7) (p stage m off cells b j : Expr 7) :
    (fun a => (frame p stage m off cells b j a).eval z x) =
      frame (p.eval z x) (stage.eval z x) (m.eval z x) (off.eval z x)
        (cells.eval z x) (b.eval z x) (j.eval z x) := by
  funext a
  unfold frame
  split <;> rfl

theorem bound {p t m off s b j B : Nat} (small : p+t+m+off+s+b+j < B) :
    ∀ a, frame p t m off s b j a < B := by
  intro a
  unfold frame
  split <;> omega

variable (a : Plan)

def load : Fin 7 → Expr 7 :=
  frame (lift a.port) 0 (closed a.count) 0 (lift a.cells) (lift a.base) (lift a.pos)

def test : Expr 7 :=
  let t : Expr 7 := .var 1
  let m : Expr 7 := .var 2
  let s : Expr 7 := .var 4
  let j : Expr 7 := .var 6
  let below := Expr.iteLt j (s-1) 1 0
  .iteLt t 1 (.iteLt j (s/2) 0 below) <|
    .iteLt 1 m below <| .iteLt m 1 0 <| .iteLt t 2 (.iteLt j (s/2) 1 0) 0

def step (u : Fin 7) : Expr 7 :=
  let p : Expr 7 := .var 0
  let t : Expr 7 := .var 1
  let m : Expr 7 := .var 2
  let off : Expr 7 := .var 3
  let k := (Expr.var 4 : Expr 7)/2
  let b : Expr 7 := .var 5
  let j : Expr 7 := .var 6
  let outer := frame p 1 m 0 k (b+k) (j-k)
  let inner := frame p (off+2) (Rows.rounds (closed a.count)) 0 k b j
  let down := frame p t (.iteLt j k (m/2) (m-m/2)) (.iteLt j k off (off+m/2))
    k (.iteLt j k b (b+k)) (.iteLt j k j (j-k))
  .iteLt t 1 (outer u) (.iteLt 1 m (down u) (inner u))

/-- Only evaluated at a join or in the fixed wire child. The other child
    is a new descent, not a subroutine returning a truth value. -/
def edge (pin last : Expr 7) : GateExpr 7 :=
  let s : Expr 7 := .var 4
  let b : Expr 7 := .var 5
  let j : Expr 7 := .var 6
  .branch s 2 (.lit false) <| .branch j (s-1)
    (.branch j last (.lit false) (.bin .and pin pin))
    (.bin .and (b+(s/2-1)) (b+s/2+(s/2-1)))

def finish (c : Bool) (leaf : GateExpr 7) : GateExpr 7 :=
  let m : Expr 7 := .var 2
  let s : Expr 7 := .var 4
  let b : Expr 7 := .var 5
  let j : Expr 7 := .var 6
  .branch m 1 (.branch j (s-1) (.lit false) (.lit c)) <|
    .branch m 2 leaf <| .branch s 2 (.lit false)
      (.bin (if c then .and else .or) (b+(s/2-1)) (b+s/2+(s/2-1)))

def leaf (c : Bool) : GateExpr 7 :=
  if c then Bit.code (.var 1 - 2) (.var 3) a.addr (.var 4) (.var 5) (.var 6)
  else edge a.data (.var 4 - 2)

def emit : GateExpr 7 :=
  .branch (.var 1) 1 (edge a.head (.var 4 / 2 - 1)) <|
    .branch (.var 1) 2 (finish false (a.leaf false)) (finish true (a.leaf true))

def machine : Loop 7 := ⟨0, a.load, test, a.step, a.emit⟩

theorem initial (z i : Nat) : a.machine.initial z i =
    frame (a.port.eval z (arg i)) 0 (dim a.count z) 0 (a.cells.eval z (arg i))
      (a.base.eval z (arg i)) (a.pos.eval z (arg i)) := by
  unfold Loop.initial machine load
  rw [eval_frame, eval_lift, eval_closed, eval_lift, eval_lift, eval_lift]
  rfl

theorem test_eq (z p t m off s b j : Nat) :
    a.machine.test.eval z (frame p t m off s b j) =
      if t < 1 then (if j < s/2 then 0 else if j < s-1 then 1 else 0) else
      if 1 < m then (if j < s-1 then 1 else 0) else
      if m < 1 then 0 else if t < 2 then (if j < s/2 then 1 else 0) else 0 := rfl

theorem advance (z p t m off s b j : Nat) :
    a.machine.advance z (frame p t m off s b j) =
      if t < 1 then frame p 1 m 0 (s/2) (b+s/2) (j-s/2) else
      if 1 < m then frame p t (if j < s/2 then m/2 else m-m/2)
        (if j < s/2 then off else off+m/2) (s/2) (if j < s/2 then b else b+s/2)
        (if j < s/2 then j else j-s/2) else
        frame p (off+2) (Series.rounds (dim a.count z)) 0 (s/2) b j := by
  let x := frame p t m off s b j
  have hw := Rows.eval_rounds (closed a.count) z (show Bank 7 from x)
  rw [eval_closed] at hw
  unfold Loop.advance machine step
  dsimp only
  by_cases ht : t < 1
  · rw [ite_eq_left ht]
    funext u
    rw [Expr.eval, ite_eq_left (show (Expr.var 1).eval z x < (1 : Expr 7).eval z x from ht)]
    exact congrFun (eval_frame z x ..) u
  rw [ite_eq_right ht]
  by_cases hm : 1 < m
  · rw [ite_eq_left hm]
    funext u
    rw [Expr.eval, ite_eq_right (show ¬(Expr.var 1).eval z x < (1 : Expr 7).eval z x from ht),
      Expr.eval, ite_eq_left (show (1 : Expr 7).eval z x < (Expr.var 2).eval z x from hm)]
    exact congrFun (eval_frame z x ..) u
  rw [ite_eq_right hm, ← hw]
  funext u
  rw [Expr.eval, ite_eq_right (show ¬(Expr.var 1).eval z x < (1 : Expr 7).eval z x from ht),
    Expr.eval, ite_eq_right (show ¬(1 : Expr 7).eval z x < (Expr.var 2).eval z x from hm)]
  exact congrFun (eval_frame z x ..) u

theorem edge_eq (pin last : Expr 7) (z p t m off s b j : Nat) :
    let x := frame p t m off s b j
    (edge pin last).eval z x = if s < 2 then .lit false else
      if j < s-1 then (if j < last.eval z x then .lit false else .bin .and (pin.eval z x) (pin.eval z x))
      else .bin .and (b+(s/2-1)) (b+s/2+(s/2-1)) := rfl

theorem emit_eq {t : Nat} (z p m off s b j : Nat) (ht : 0 < t) :
    let c := decide (1 < t)
    a.machine.emit.eval z (frame p t m off s b j) =
      if m < 1 then (if j < s-1 then .lit false else .lit c) else
      if m < 2 then (a.leaf c).eval z (frame p t m off s b j) else
      if s < 2 then .lit false else
        .bin (if c then .and else .or) (b+(s/2-1)) (b+s/2+(s/2-1)) := by
  change (if t < 1 then _ else if t < 2 then
    (finish false (a.leaf false)).eval z (frame p t m off s b j) else
    (finish true (a.leaf true)).eval z (frame p t m off s b j)) = _
  rw [ite_eq_right (by omega)]
  by_cases h : 1 < t
  · rw [ite_eq_right (by omega), decide_eq_true h]; rfl
  · rw [ite_eq_left (by omega), decide_eq_false h]; rfl

#print axioms initial
#print axioms advance
#print axioms emit_eq

end Plan
end CCV.MuxCursor
