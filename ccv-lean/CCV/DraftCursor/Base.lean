import CCV.Picks.Main
import CCV.MuxCursor.Bit
import CCV.Replay.Uniform

namespace CCV.DraftCursor
open Picks IndexExpr Registers

def width (m : Nat) := (m+2).log2 + 1
def rankLen (m n : Nat) := n * m * width m
def rows (m : Nat) := m + m + m*m
def descLen (m : Nat) := rows m * Encoding.stride (fieldWidth m)
def addr (m n t j k : Nat) := (t%n*m + j) * width m + k

variable {m n : Nat}

def Reads (n : Nat) (r : Fin m → Ranking m) (x : Nat → Bool) : Prop :=
  ∀ t j : Fin m, ∀ k, k < width m → x (addr m n t.val j.val k) = ((r t).item j).val.testBit k

def Archive (n : Nat) (r : Fin m → Ranking m) (x : Nat → Bool) : Prop :=
  ∀ p, p < 2 * rows m → x (rankLen m n + p) = ((execute r).out p).getD false

/-- Literal codes 0 and 1 are constants, 2+2*i+b tests input i against b. -/
def test (i : Nat) (b : Bool) := 2 + 2*i + b.toNat
def Holds (x : Nat → Bool) (l : Nat) : Prop :=
  if l < 2 then l = 1 else x ((l-2)/2) = decide (l%2 = 1)

@[simp] theorem holds_test (x : Nat → Bool) (i : Nat) (b : Bool) :
    Holds x (test i b) ↔ x i = b := by
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  have h : ¬test i b < 2 := by unfold test; omega
  have hi : (test i b - 2)/2 = i := by unfold test; omega
  have hr : test i b % 2 = b.toNat := by unfold test; omega
  rw [Holds, ite_eq_right h, hi, hr]
  cases b <;> rfl

@[simp] theorem holds_const (x : Nat → Bool) (b : Bool) : Holds x b.toNat ↔ b = true := by
  cases b <;> simp [Holds]

abbrev Matrix := Nat → Nat → Nat → Nat → Nat → Nat

def Truth (f : Matrix) (m n : Nat) (x : Nat → Bool) (p : Nat) : Prop :=
  ∃ a, a < m*m ∧ ∀ k, k < width m + width m + 2 → Holds x (f m n p a k)

/-- A fixed address expression, also on padding lanes and on invalid parameters. -/
structure Quote (f : Matrix) where
  code : {v : Nat} → Expr v → Expr v → Expr v → Expr v → Expr v → Expr v
  spec : ∀ {v : Nat} (m n p a k : Expr v) (z : Nat) (s : Bank v),
    (code m n p a k).eval z s = f (m.eval z s) (n.eval z s) (p.eval z s) (a.eval z s) (k.eval z s)

end CCV.DraftCursor
