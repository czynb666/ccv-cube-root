import CCV.IndexExpr.RowsShape
import CCV.SeriesDag.Encoded

namespace CCV.IndexExpr.Rows
open Registers

variable {v : Nat}

def gates (w n m : Expr v) : Expr v :=
  (height w n m + 3) * (columns n * patchSlots w n m)

def cost (w n m : Expr v) : Expr v := gates (field w n) n m

/-- Count blocks through the target, then take the last slot. This uses just
    one copy of the slot-count expression, even for an arbitrary base. -/
def outlet (w n m b i j : Expr v) : Expr v :=
  b + (((height w n m + 2) * columns n + index n i j + 1) * patchSlots w n m - 1)

def terminal (w n m i j : Expr v) : Expr v :=
  outlet (field w n) n m (inputs w n m) i j

def flag (w n m : Expr v) : Expr v := terminal w n m (11*n + 2*n) 0

def rowBus (w n m j : Expr v) : Expr v :=
  let d := stride (11*n)
  terminal w n m (j / d) (j % d)

def maskBus (w n m i j : Expr v) : Expr v := terminal w n m i (stride (11*n) + j)

def portBus (w n m p j : Expr v) : Expr v := terminal w n m (11*n + p) j

def present (w n m p : Expr v) : Expr v := portBus w n m p 0

theorem eval_gates (w n m : Expr v) (z : Nat) (s : Bank v) :
    (gates w n m).eval z s = RowLayout.gates (w.eval z s) (n.eval z s) (m.eval z s) := by
  change ((height w n m).eval z s + 3) * ((columns n).eval z s * (patchSlots w n m).eval z s) = _
  rw [eval_height, eval_columns, eval_patchSlots, RowLayout.gates, RowLayout.steps]

theorem eval_cost (w n m : Expr v) (z : Nat) (s : Bank v) :
    (cost w n m).eval z s = RowLayout.cost (w.eval z s) (n.eval z s) (m.eval z s) := by
  rw [cost, eval_gates, eval_field, RowLayout.cost]

private theorem block_root (b t c i h : Nat) :
    b + ((t*c + i + 1) * Sharing.slots h - 1) =
      Sharing.root (b + t * (c * Sharing.slots h) + i * Sharing.slots h) h := by
  rw [Nat.succ_mul, Nat.add_sub_assoc (Sharing.slots_pos h), Nat.add_mul, Nat.mul_assoc]
  simp only [Sharing.root, Nat.add_assoc]

theorem eval_outlet (w n m b i j : Expr v) (z : Nat) (s : Bank v) :
    (outlet w n m b i j).eval z s = RowLayout.outlet (w.eval z s) (n.eval z s) (m.eval z s)
      (b.eval z s) (i.eval z s) (j.eval z s) := by
  change b.eval z s + ((((height w n m).eval z s + 2) * (columns n).eval z s +
    (index n i j).eval z s + 1) * (patchSlots w n m).eval z s - 1) = _
  rw [eval_height, eval_columns, eval_index, eval_patchSlots]
  exact block_root _ _ _ _ _

theorem eval_terminal (w n m i j : Expr v) (z : Nat) (s : Bank v) :
    (terminal w n m i j).eval z s = RowLayout.terminal (w.eval z s) (n.eval z s) (m.eval z s)
      (i.eval z s) (j.eval z s) := by
  rw [terminal, eval_outlet, eval_field, eval_inputs, ← RowLayout.field_inputs]
  rfl

theorem eval_flag (w n m : Expr v) (z : Nat) (s : Bank v) :
    (flag w n m).eval z s = RowLayout.flag (w.eval z s) (n.eval z s) (m.eval z s) :=
  eval_terminal w n m (11*n + 2*n) 0 z s

theorem eval_rowBus (w n m j : Expr v) (z : Nat) (s : Bank v) :
    (rowBus w n m j).eval z s = RowLayout.rowBus (n.eval z s)
      (RowLayout.terminal (w.eval z s) (n.eval z s) (m.eval z s)) (j.eval z s) := by
  rw [rowBus, eval_terminal]
  exact congrArg (fun d => RowLayout.terminal (w.eval z s) (n.eval z s) (m.eval z s)
    (j.eval z s / d) (j.eval z s % d)) (eval_stride (11*n) z s)

theorem eval_maskBus (w n m i j : Expr v) (z : Nat) (s : Bank v) :
    (maskBus w n m i j).eval z s = RowLayout.maskBus (n.eval z s)
      (RowLayout.terminal (w.eval z s) (n.eval z s) (m.eval z s)) (i.eval z s) (j.eval z s) := by
  rw [maskBus, eval_terminal]
  exact congrArg (fun d => RowLayout.terminal (w.eval z s) (n.eval z s) (m.eval z s)
    (i.eval z s) (d + j.eval z s)) (eval_stride (11*n) z s)

theorem eval_portBus (w n m p j : Expr v) (z : Nat) (s : Bank v) :
    (portBus w n m p j).eval z s = RowLayout.portBus (n.eval z s)
      (RowLayout.terminal (w.eval z s) (n.eval z s) (m.eval z s)) (p.eval z s) (j.eval z s) :=
  eval_terminal w n m (11*n + p) j z s

theorem eval_present (w n m p : Expr v) (z : Nat) (s : Bank v) :
    (present w n m p).eval z s = SeriesDag.Encoded.present
      (w.eval z s) (n.eval z s) (m.eval z s) (p.eval z s) :=
  eval_portBus w n m p 0 z s

#print axioms eval_cost
#print axioms eval_outlet
#print axioms eval_terminal
#print axioms eval_flag
#print axioms eval_rowBus
#print axioms eval_maskBus
#print axioms eval_portBus
#print axioms eval_present

end CCV.IndexExpr.Rows
