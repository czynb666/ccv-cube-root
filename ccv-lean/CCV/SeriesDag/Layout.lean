import CCV.SeriesDag.Base
import CCV.Encoding.Tree

namespace CCV.SeriesDag
open Sharing Series

/-- Row-major binary layout: an operation flag, a variant flag and two
    little-endian addresses. Source rows ignore both addresses. -/
def stride (m : Nat) := 2 + rounds m + rounds m
def layoutBits (m : Nat) := m * stride m

def rowView {α : Type} (m : Nat) (u : Nat → α) (i j : Nat) :=
  u (i*stride m + j % stride m)

def readField (x : Env) (k t : Nat) := Words.val x k (fun j => .var (t+j))

def readRow (k : Nat) (x : Env) : Row :=
  if x 0 then
    if x 1 then .avg (readField x k 2) (readField x k (2+k)) else .inv (readField x k 2)
  else if x 1 then .minus else .plus

def readLayout (m : Nat) (x : Env) : Nat → Row := fun i => readRow (rounds m) (rowView m x i)

namespace Layout
open Words

def plus : Expr := .and (.not (.var 0)) (.not (.var 1))
def minus : Expr := .and (.not (.var 0)) (.var 1)
def inv (k j : Nat) : Expr := .and (.and (.var 0) (.not (.var 1))) (Encoding.eqBits 2 k j)
def lhs (k j : Nat) : Expr := .and (.and (.var 0) (.var 1)) (Encoding.eqBits 2 k j)
def rhs (k j : Nat) : Expr := .and (.and (.var 0) (.var 1)) (Encoding.eqBits (2+k) k j)

theorem eval_plus (x : Env) (k : Nat) : plus.eval x = isPlus (readRow k x) := by
  cases h : x 0 <;> cases e : x 1 <;> simp [plus, Expr.eval, readRow, h, e, isPlus]

theorem eval_minus (x : Env) (k : Nat) : minus.eval x = isMinus (readRow k x) := by
  cases h : x 0 <;> cases e : x 1 <;> simp [minus, Expr.eval, readRow, h, e, isMinus]

theorem eval_inv (x : Env) (k j : Nat) : (inv k j).eval x = isInv (readRow k x) j := by
  apply Bool.eq_iff_iff.mpr
  cases h : x 0 <;> cases e : x 1 <;>
    simp [inv, Expr.eval, readRow, h, e, isInv, readField, Encoding.eval_eqBits]

theorem eval_lhs (x : Env) (k j : Nat) : (lhs k j).eval x = isLhs (readRow k x) j := by
  apply Bool.eq_iff_iff.mpr
  cases h : x 0 <;> cases e : x 1 <;>
    simp [lhs, Expr.eval, readRow, h, e, isLhs, readField, Encoding.eval_eqBits]

theorem eval_rhs (x : Env) (k j : Nat) : (rhs k j).eval x = isRhs (readRow k x) j := by
  apply Bool.eq_iff_iff.mpr
  cases h : x 0 <;> cases e : x 1 <;>
    simp [rhs, Expr.eval, readRow, h, e, isRhs, readField, Encoding.eval_eqBits]

def signals (m : Nat) := 2+m+m+m
def height (m : Nat) := rounds (rounds m) + 3

def body (m : Nat) : Word := fun t =>
  if t = 0 then plus else if t = 1 then minus else
  if t < 2+m then inv (rounds m) (t-2) else
  if t < 2+m+m then lhs (rounds m) (t-(2+m)) else rhs (rounds m) (t-(2+m+m))

theorem shallow (m : Nat) : Shallow (signals m) (body m) (height m) := by
  intro i _
  have h := Encoding.depth_eqBits_of_le 2 _ (i-2) (rounds_cover (rounds m))
  have l := Encoding.depth_eqBits_of_le 2 _ (i-(2+m)) (rounds_cover (rounds m))
  have r := Encoding.depth_eqBits_of_le (2+rounds m) _ (i-(2+m+m)) (rounds_cover (rounds m))
  unfold body height
  repeat' split
  all_goals simp only [plus, minus, inv, lhs, rhs, Expr.depth] <;> omega

def collect (m : Nat) (a : Nat → Bus) : Pins :=
  ⟨fun i => a i 0, fun i => a i 1, fun i j => a i (2+j),
    fun i j => a i (2+m+j), fun i j => a i (2+m+m+j)⟩

end Layout
end CCV.SeriesDag
