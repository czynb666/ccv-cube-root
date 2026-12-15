import CCV.MixedDigits.PathMachine
import CCV.MixedDigits.UnaryMachine
import CCV.IndexExpr.Formula

namespace CCV.MixedDigits.Labels
open IndexExpr Path
open Slots.Mix (Node)
open MixedStatic (Field)

variable {v z k : Nat} {s : Registers.Bank v}

structure Cell (α : Type) where
  tag : α
  p : α
  q : α
  x : α
  y : α

def Cell.map {α β : Type} (f : α → β) (u : Cell α) : Cell β :=
  ⟨f u.tag, f u.p, f u.q, f u.x, f u.y⟩

def view (x y : Fin (k+1)) : Node (k+1) → Cell Nat
  | .src .high => ⟨1,0,0,0,0⟩
  | .src .low => ⟨2,0,0,0,0⟩
  | .un .inv a => ⟨0,a,0,0,0⟩
  | .un (.lin (.perm f)) a => ⟨4,a,0,(f x).val,(f y).val⟩
  | .un (.lin o) a => let u := unaryLabel 0 o; ⟨u.tag,a,0,u.left,u.right⟩
  | .bin o a b => let u := binaryLabel o; ⟨u.tag,a,b,u.left,u.right⟩

def info (x y : Fin (k+1)) (q : Candidate k) := (q.map (view x y)).getD ⟨0,0,0,0,0⟩

def mode : Field → Nat
  | .u => 0
  | .A _ => 1
  | .Q .. => 2

def filter (m : Nat) (u : Cell Nat) : Cell Nat :=
  if (if u.tag < 3 then 0 else 1) = m then u else ⟨0,u.p,u.q,0,0⟩

theorem info_eq (F : Field) (q : Candidate k) :
    filter (mode F) (info (F.probe k) (Fin.last k) q) =
      ⟨(describe F q).tag, parent q, other q, (describe F q).left, (describe F q).right⟩ := by
  cases q with
  | none => cases F <;> rfl
  | some row =>
    cases row with
    | src o => cases o <;> cases F <;> rfl
    | un o a =>
      cases o with
      | inv => cases F <;> rfl
      | lin o => cases o <;> cases F <;> rfl
    | bin o a b =>
      cases o with
      | seed u => rcases u with (_|_) | (_|_|_) <;> cases F <;> rfl
      | addLc f => cases f <;> cases F <;> rfl
      | _ => cases F <;> rfl

abbrev Code (v : Nat) := Cell (Form v)
def mean (z : Nat) (s : Registers.Bank v) (x : Code v) := x.map fun u => u.val z s

def blank : Code v := ⟨0,0,0,0,0⟩
def lo : Code v := ⟨2,0,0,0,0⟩
def inv (a : Form v) : Code v := ⟨0,a,0,0,0⟩
def pair (a b : Form v) : Code v := ⟨10,a,b,0,0⟩
def seed (tag x z : Form v) : List (Code v) := [⟨1,0,0,0,0⟩,lo,⟨tag,z,z+1,x,0⟩]

/-- `u` is the raw result, and the first low source follows immediately. -/
def tail (u tag x y : Form v) : List (Code v) :=
  [lo, pair u (u+1), inv (u+2), lo, ⟨tag,u+3,u+4,x,y⟩, inv (u+5)]

def blocks (a b x y z : Form v) : Nat → List (Code v)
  | 2 | 8 => seed 7 0 z
  | 3 | 9 => seed 8 0 z
  | 6 => [inv a] ++ tail z 12 0 0
  | 7 | 13 => [inv a,inv b,pair z (z+1),inv (z+2)] ++ tail (z+3) 13 0 0 ++
    [pair a b] ++ tail (z+10) 14 0 0
  | 10 => seed 9 x z
  | 11 => [inv a,⟨3,z,0,0,0⟩] ++ tail (z+1) 15 0 0
  | 12 => [⟨4,a,0,x,y⟩]
  | 14 => [⟨11,a,b,x,y⟩] ++ tail z 17 x y
  | 15 => [inv a,⟨5,z,0,x,0⟩,inv (z+1)] ++ tail (z+2) 12 0 0 ++
    [⟨6,a,0,x,0⟩] ++ tail (z+9) 16 0 0
  | _ => []

def choose (t : Expr v) (l r : Form v) : Form v :=
  ⟨.iteLt t 1 r.term l.term, fun z s => if t.eval z s < 1 then r.val z s else l.val z s, by
    intro z s; rw [Expr.eval, r.spec, l.spec]; rfl⟩
def mux (t : Expr v) (l r : Code v) : Code v :=
  ⟨choose t l.tag r.tag, choose t l.p r.p, choose t l.q r.q, choose t l.x r.x, choose t l.y r.y⟩

theorem eval_mux (t : Expr v) (l r : Code v) :
    mean z s (mux t l r) = if t.eval z s = 0 then mean z s r else mean z s l := by
  simp only [mean, Cell.map, mux, choose, Nat.lt_one_iff]
  split <;> rfl

def fetch (pos : Expr v) : List (Code v) → Code v
  | [] => blank
  | h::t => mux pos (fetch (pos-1) t) h

theorem fetch_eval (pos : Expr v) (xs : List (Code v)) :
    mean z s (fetch pos xs) = ((xs.map (mean z s))[pos.eval z s]?).getD ⟨0,0,0,0,0⟩ := by
  induction xs generalizing pos with
  | nil => simp [fetch, mean, blank, Cell.map]; rfl
  | cons h t ih =>
    rw [fetch, eval_mux, ih, List.map_cons]
    change (if pos.eval z s = 0 then _ else (_[pos.eval z s - 1]?).getD _) = _
    cases pos.eval z s <;> rfl

def table (tag : Expr v) (f : Nat → Code v) : Nat → Code v
  | 0 => blank
  | n+1 => mux (Control.eqE tag (.lit n) 1 0) (f n) (table tag f n)

theorem table_eval (tag : Expr v) (f : Nat → Code v) (n : Nat) :
    mean z s (table tag f n) = if tag.eval z s < n then mean z s (f (tag.eval z s))
      else mean z s blank := by
  induction n with
  | zero => simp [table]
  | succ n ih =>
    rw [table, eval_mux, ih, Control.eval_eqE]
    change (if (if tag.eval z s = n then (1 : Nat) else 0) = 0 then _ else _) = _
    by_cases h : tag.eval z s = n
    · simp [h]
    · simp [h,show tag.eval z s < n+1 ↔ tag.eval z s < n by omega]

#print axioms info_eq
#print axioms fetch_eval
#print axioms table_eval
end CCV.MixedDigits.Labels
