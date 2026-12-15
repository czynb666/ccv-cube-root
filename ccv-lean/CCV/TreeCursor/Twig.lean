import CCV.TreeCursor.TwigBit
import CCV.IndexExpr.RowsShape

namespace CCV.TreeCursor.Twig
open Registers Replay Sharing IndexExpr

variable {v : Nat}

def offset (w n m t : Expr v) : Expr v := Rows.inputs w n m + t * Rows.columns n

def prevReg (w n m t p q : Expr v) : Expr v := offset w n m (t-1) + Rows.index n p q

theorem eval_offset (w n m t : Expr v) (z : Nat) (x : Bank v) :
    (offset w n m t).eval z x =
      RowLayout.offset (w.eval z x) (n.eval z x) (m.eval z x) (t.eval z x) := by
  change (Rows.inputs w n m).eval z x + t.eval z x * (Rows.columns n).eval z x = _
  rw [Rows.eval_inputs, Rows.eval_columns, RowLayout.offset]

theorem eval_prevReg (w n m t p q : Expr v) (z : Nat) (x : Bank v) :
    (prevReg w n m t p q).eval z x = RowLayout.reg (w.eval z x) (n.eval z x) (m.eval z x)
      (t.eval z x - 1) (p.eval z x) (q.eval z x) := by
  change (offset w n m (t-1)).eval z x + (Rows.index n p q).eval z x = _
  rw [eval_offset, Rows.eval_index]
  rfl

def compose (w n m t p q off cells base j : Expr v) : GateExpr v :=
  andVars (Rows.inputs w n m) (Rows.patchSlots w n m) (offset w n m t)
    (prevReg w n m t p off) (prevReg w n m t off q) cells base j

theorem eval_compose (w n m t p q off cells base j : Expr v) (z : Nat) (x : Bank v)
    {h : Nat} (hc : cells.eval z x = slots h) (F : Nat → RowLayout.Table) :
    let W := w.eval z x
    let N := n.eval z x
    let M := m.eval z x
    let T := t.eval z x
    let a := RowLayout.sheet W N M F
    (compose w n m t p q off cells base j).eval z x =
      slot (a.wire a.inputs id) h (Encoding.Circuit.clip (RowLayout.offset W N M T)
        (.and (RowLayout.prev W N M (T-1) (p.eval z x) (off.eval z x))
          (RowLayout.prev W N M (T-1) (off.eval z x) (q.eval z x))))
        (base.eval z x) (j.eval z x) := by
  let a := RowLayout.sheet (w.eval z x) (n.eval z x) (m.eval z x) F
  dsimp only
  rw [compose, eval_andVars _ _ _ _ _ _ _ _ z x a (Rows.eval_inputs ..) (Rows.eval_patchSlots ..) hc,
    eval_offset, eval_prevReg, eval_prevReg]
  rfl

def port (w n m t p q off cells base j : Expr v) : GateExpr v :=
  let l := readVar (Rows.inputs w n m) (Rows.patchSlots w n m) (offset w n m t)
    (prevReg w n m t p off)
  fork .and l (bit (option q off)) cells base j

theorem eval_port (w n m t p q off cells base j : Expr v) (z : Nat) (x : Bank v)
    {h : Nat} (hc : cells.eval z x = slots h) (F : Nat → RowLayout.Table) :
    let W := w.eval z x
    let N := n.eval z x
    let M := m.eval z x
    let T := t.eval z x
    let a := RowLayout.sheet W N M F
    (port w n m t p q off cells base j).eval z x =
      slot (a.wire a.inputs id) h (Encoding.Circuit.clip (RowLayout.offset W N M T)
        (.and (RowLayout.prev W N M (T-1) (p.eval z x) (off.eval z x))
          (.lit (RowLayout.optionBit (q.eval z x) (some (off.eval z x))))))
        (base.eval z x) (j.eval z x) := by
  intro W N M T a
  have hl := tracks_readVar (Rows.inputs w n m) (Rows.patchSlots w n m) (offset w n m t)
    (prevReg w n m t p off) z x a (Rows.eval_inputs ..) (Rows.eval_patchSlots ..)
  rw [eval_offset, eval_prevReg] at hl
  let u := RowLayout.prev W N M (T-1) (p.eval z x) (off.eval z x)
  let b := RowLayout.optionBit (q.eval z x) (some (off.eval z x))
  exact Tracks.fork (e := Encoding.Circuit.clip (RowLayout.offset W N M T) (.and u (.lit b)))
    (op := .and) rfl hl (tracks_bit _ (eval_option q off z x)) cells base j hc

#print axioms eval_offset
#print axioms eval_prevReg
#print axioms eval_compose
#print axioms eval_port

end CCV.TreeCursor.Twig
