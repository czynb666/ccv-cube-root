import CCV.IndexExpr.Syntax
import CCV.RowLayout.Budget

namespace CCV.IndexExpr.Rows
open Registers

variable {v : Nat}

def field (w n : Expr v) : Expr v := .iteLt n 1 0 w

def inputs (w n m : Expr v) : Expr v := n * (3 + w + w) + m

def scale (w n m : Expr v) : Expr v := w + 2*n + m + 3

def height (w n m : Expr v) : Expr v := (scale w n m).log + 1

def rounds (M : Expr v) : Expr v := .iteLt M 2 0 ((M - 1).log + 1)

def stride (M : Expr v) : Expr v := 2 + rounds M + rounds M

def pitch (n : Expr v) : Expr v :=
  let M := 11*n
  stride M + (2 + M + M + M)

def bands (n : Expr v) : Expr v := 11*n + 2*n + 1

def columns (n : Expr v) : Expr v := bands n * pitch n

def index (n i j : Expr v) : Expr v := i * pitch n + j

/-- The variable factor is `2^height`. Both exponents in the syntax are fixed. -/
def patchSlots (w n m : Expr v) : Expr v :=
  ((scale w n m).top * 2).powC 16 * (2 : Expr v).powC 53 - 1

theorem eval_field (w n : Expr v) (z : Nat) (s : Bank v) :
    (field w n).eval z s = RowLayout.field (w.eval z s) (n.eval z s) := by
  change (if n.eval z s < 1 then 0 else w.eval z s) = _
  simp only [Nat.lt_one_iff, RowLayout.field]

theorem eval_inputs (w n m : Expr v) (z : Nat) (s : Bank v) :
    (inputs w n m).eval z s = RowLayout.inputs (w.eval z s) (n.eval z s) (m.eval z s) := rfl

theorem eval_scale (w n m : Expr v) (z : Nat) (s : Bank v) :
    (scale w n m).eval z s = Encoding.scale (w.eval z s) (n.eval z s) (m.eval z s) := rfl

theorem eval_height (w n m : Expr v) (z : Nat) (s : Bank v) :
    (height w n m).eval z s = Encoding.height (w.eval z s) (n.eval z s) (m.eval z s) := rfl

theorem eval_rounds (M : Expr v) (z : Nat) (s : Bank v) :
    (rounds M).eval z s = Series.rounds (M.eval z s) := by
  change (if M.eval z s < 1+1 then 0 else (M.eval z s - 1).log2 + 1) = _
  simp only [Nat.lt_succ_iff, Series.rounds]

theorem eval_stride (M : Expr v) (z : Nat) (s : Bank v) :
    (stride M).eval z s = SeriesDag.stride (M.eval z s) := by
  change 2 + (rounds M).eval z s + (rounds M).eval z s = _
  rw [eval_rounds, SeriesDag.stride]

theorem eval_pitch (n : Expr v) (z : Nat) (s : Bank v) :
    (pitch n).eval z s = RowLayout.pitch (n.eval z s) :=
  congrArg (· + SeriesDag.Layout.signals (11*n.eval z s)) (eval_stride (11*n) z s)

theorem eval_bands (n : Expr v) (z : Nat) (s : Bank v) :
    (bands n).eval z s = RowLayout.bands (n.eval z s) := rfl

theorem eval_columns (n : Expr v) (z : Nat) (s : Bank v) :
    (columns n).eval z s = RowLayout.columns (n.eval z s) :=
  congrArg (RowLayout.bands (n.eval z s) * ·) (eval_pitch n z s)

theorem eval_index (n i j : Expr v) (z : Nat) (s : Bank v) :
    (index n i j).eval z s = RowLayout.index (n.eval z s) (i.eval z s) (j.eval z s) :=
  congrArg (fun p => i.eval z s * p + j.eval z s) (eval_pitch n z s)

theorem eval_patchSlots (w n m : Expr v) (z : Nat) (s : Bank v) :
    (patchSlots w n m).eval z s =
      Sharing.slots (RowLayout.wide (w.eval z s) (n.eval z s) (m.eval z s)) := by
  change (((scale w n m).top * 2).powC 16).eval z s * ((2 : Expr v).powC 53).eval z s - 1 = _
  rw [Expr.eval_powC, Expr.eval_powC, Sharing.slots, RowLayout.wide,
    Nat.add_assoc _ 52 1, Nat.pow_add 2 (16 * _), Nat.mul_comm 16, Nat.pow_mul,
    Encoding.height, Nat.pow_succ 2 (Encoding.scale _ _ _).log2]
  rfl

#print axioms eval_pitch
#print axioms eval_patchSlots

end CCV.IndexExpr.Rows
