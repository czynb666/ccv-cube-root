import CCV.MuxCursor.Frame
import CCV.TreeCursor.Walker

namespace CCV.BuildCursor.Carry
open IndexExpr Registers Replay Sharing Sharing.Cursor TreeCursor MuxCursor.Plan

/-- The three descriptor fields occupy registers 1, 2 and 3 of `Plan.frame`. -/
structure Desc (α : Type) where
  tag : α
  span : α
  off : α

def Desc.eval (z : Nat) (s : Bank 7) (d : Desc (Expr 7)) : Desc Nat :=
  ⟨d.tag.eval z s, d.span.eval z s, d.off.eval z s⟩

def Desc.branch (a b : Expr 7) (l r : Desc (Expr 7)) : Desc (Expr 7) :=
  ⟨.iteLt a b l.tag r.tag, .iteLt a b l.span r.span, .iteLt a b l.off r.off⟩

theorem Desc.eval_branch (a b : Expr 7) (l r : Desc (Expr 7)) (z : Nat) (s : Bank 7) :
    (branch a b l r).eval z s = if a.eval z s < b.eval z s then l.eval z s else r.eval z s := by
  simp only [branch, eval, Expr.eval]
  split <;> rfl

/-- Finite decisions on the current frame, not a tree of recursive calls. -/
inductive Node where
  | leaf (g : GateExpr 7)
  | fork (op : Op) (l r : Desc (Expr 7))
  | branch (a b : Expr 7) (t f : Node)

namespace Node

def eval (z : Nat) (s : Bank 7) : Node → View (Desc Nat)
  | .leaf g => .leaf (g.eval z s)
  | .fork op l r => .fork op (l.eval z s) (r.eval z s)
  | .branch a b t f => if a.eval z s < b.eval z s then t.eval z s else f.eval z s

def test : Node → Expr 7
  | .leaf _ => 0
  | .fork .. => .iteLt (.var 6) (.var 4 - 1) 1 0
  | .branch a b t f => .iteLt a b t.test f.test

def emit : Node → GateExpr 7
  | .leaf g => .branch (.var 6) (.var 4 - 1) (.lit false) g
  | .fork op _ _ =>
    let b : Expr 7 := .var 5
    let k : Expr 7 := .var 4 / 2
    .branch (.var 4) 2 (.lit false) (.bin op (b+(k-1)) (b+k+(k-1)))
  | .branch a b t f => .branch a b t.emit f.emit

def child : Node → Desc (Expr 7)
  | .leaf _ => ⟨0, 0, 0⟩
  | .fork _ l r => .branch (.var 6) (.var 4 / 2) l r
  | .branch a b t f => .branch a b t.child f.child

def loop (d : Node) (load : Fin 7 → Expr 7) : Loop 7 :=
  let k : Expr 7 := .var 4 / 2
  let b : Expr 7 := .var 5
  let j : Expr 7 := .var 6
  ⟨0, load, d.test, frame (.var 0) d.child.tag d.child.span d.child.off k
    (.iteLt j k b (b+k)) (.iteLt j k j (j-k)), d.emit⟩

def go (s j : Nat) : View (Desc Nat) → Nat
  | .leaf _ => 0
  | .fork .. => if j < s-1 then 1 else 0

def answer (s b j : Nat) : View (Desc Nat) → Gate
  | .leaf g => if j < s-1 then .lit false else g
  | .fork op _ _ => if s < 2 then .lit false else .bin op (b+(s/2-1)) (b+s/2+(s/2-1))

def pick (s j : Nat) : View (Desc Nat) → Desc Nat
  | .leaf _ => ⟨0, 0, 0⟩
  | .fork _ l r => if j < s/2 then l else r

variable (d : Node) (load : Fin 7 → Expr 7) (z : Nat)

theorem eval_test (x : Bank 7) :
    d.test.eval z x = go (x 4) (x 6) (d.eval z x) := by
  induction d with
  | leaf | fork => rfl
  | branch a b t f it iF =>
    rw [test, Expr.eval, eval, it, iF]
    split <;> rfl

theorem eval_emit (x : Bank 7) :
    d.emit.eval z x = answer (x 4) (x 5) (x 6) (d.eval z x) := by
  induction d with
  | leaf | fork => rfl
  | branch a b t f it iF =>
    rw [emit, GateExpr.eval, eval, it, iF]
    split <;> rfl

theorem eval_child (x : Bank 7) :
    d.child.eval z x = pick (x 4) (x 6) (d.eval z x) := by
  induction d with
  | leaf => rfl
  | fork => rw [child, Desc.eval_branch]; rfl
  | branch a b t f it iF =>
    rw [child, Desc.eval_branch, eval, it, iF]
    split <;> rfl

def state (i : Nat) (u : Desc Nat) (s b j : Nat) : Bank 7 :=
  frame i u.tag u.span u.off s b j

theorem advance (i : Nat) (u : Desc Nat) (s b j : Nat) :
    (d.loop load).advance z (state i u s b j) =
      state i (pick s j (d.eval z (state i u s b j))) (s/2)
        (if j < s/2 then b else b+s/2) (if j < s/2 then j else j-s/2) := by
  unfold Loop.advance loop
  rw [eval_frame]
  have h : d.child.eval z (state i u s b j) = pick s j (d.eval z (state i u s b j)) :=
    d.eval_child z _
  rw [← h]
  rfl

def rep {α : Type} (i : Nat) (enc : α → Desc Nat) (h : Nat) (u : α) (b j : Nat) : Bank 7 :=
  state i (enc u) (slots h) b j

def valid {α : Type} (P : α → Prop) (limit h : Nat) (u : α) (b j : Nat) : Prop :=
  P u ∧ b + slots h ≤ limit ∧ j < slots h

/-- The descriptor invariant is independent of postorder addressing. The two
    copies of `limit` bound `b + slots h` and the relative slot separately. -/
theorem simulate {α : Type} {i limit r : Nat} (next : α → View α) (enc : α → Desc Nat)
    (P : α → Prop) (pres : ∀ u, P u → (next u).Both P)
    (small : ∀ u, P u → i + (enc u).tag + (enc u).span + (enc u).off + limit + limit < (z+2)^r)
    (law : ∀ u s b j, d.eval z (state i (enc u) s b j) = (next u).map enc) :
    Walker.Local (d.loop load) r z next (rep i enc) (valid P limit) := by
  intro h u b j hu
  obtain ⟨fit, room, pos⟩ := hu
  refine ⟨MuxCursor.Plan.bound (by have := small u fit; omega), ?_⟩
  have t : (d.loop load).test.eval z (rep i enc h u b j) = go (slots h) j ((next u).map enc) :=
    (d.eval_test z _).trans (congrArg (go (slots h) j) (law u _ b j))
  have e : (d.loop load).emit.eval z (rep i enc h u b j) =
      answer (slots h) b j ((next u).map enc) :=
    (d.eval_emit z _).trans (congrArg (answer (slots h) b j) (law u _ b j))
  have a := d.advance load z i (enc u) (slots h) b j
  rw [law] at a
  have keep := pres u fit
  cases he : next u with
  | leaf g =>
    rw [he, View.map, go] at t
    rw [he, View.map, answer] at e
    refine ⟨t, e.trans ?_⟩
    unfold padGate
    by_cases last : j = slots h - 1
    · rw [ite_eq_right (by omega), ite_eq_left last]
    · rw [ite_eq_left (by omega), ite_eq_right last]
  | fork op l right =>
    rw [he, View.Both] at keep
    rw [he, View.map, go] at t
    rw [he, View.map, answer] at e
    rw [he, View.map, pick] at a
    cases h with
    | zero =>
      rw [ite_eq_right (show ¬j < slots 0 - 1 from Nat.not_lt_zero _)] at t
      rw [ite_eq_left (show slots 0 < 2 by decide)] at e
      exact ⟨t, e⟩
    | succ h =>
      dsimp only
      have hs := slots_step h
      have hp := slots_pos h
      have half : slots (h+1)/2 = slots h := by omega
      rw [half] at a
      by_cases left : j < slots h
      · rw [ite_eq_left left]
        rw [ite_eq_left (by omega)] at t
        simp only [ite_eq_left left] at a
        exact ⟨by rw [t]; decide, a, keep.1, by omega, left⟩
      rw [ite_eq_right left]
      by_cases lt : j < slots h + slots h
      · rw [ite_eq_left lt]
        rw [ite_eq_left (by omega)] at t
        simp only [ite_eq_right left] at a
        exact ⟨by rw [t]; decide, a, keep.2, by omega, by omega⟩
      rw [ite_eq_right lt]
      rw [ite_eq_right (by omega)] at t
      rw [ite_eq_right (by omega), half] at e
      exact ⟨t, e⟩

#print axioms simulate

end Node
end CCV.BuildCursor.Carry
