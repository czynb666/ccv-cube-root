import Std
import CCV.Model.Named

namespace CCV.Pressure

structure Ops (K : Type) where
  meet : K → K → K
  join : K → K → K

def step {K W : Type} [DecidableEq W] (g : Ops K) (v : W → K) (p : W × W) (i : W) : K :=
  if i = p.1 then g.meet (v p.1) (v p.2)
  else if i = p.2 then g.join (v p.1) (v p.2) else v i

def run {K W : Type} [DecidableEq W] (g : Ops K) (v : W → K) (ps : List (W × W)) :=
  ps.foldl (step g) v

def treeValue {K : Type} (g : Ops K) (R : K) : Nat → K
  | 0 => R
  | n+1 => g.meet (treeValue g R n) (treeValue g R n)

open Lean.Grind
variable {K : Type} [Field K]

def scalar (R : K) : Ops K where
  meet x y := x * y / (x + y) + 1 / (2 * R)
  join x y := (1 / (x + y) + 1 / (2 * R))⁻¹

def corr (R c H : K) := (H + 1 / R) / (1 + c * (H + 1 / R) / R)

def corrected (R : K) : Ops K where
  meet x y := corr R (1 / 3) (x * y / (x + y))
  join x y := corr R (2 / 3) (x + y)

def decode (x : K) : K := (1 + x⁻¹)⁻¹

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def Valid (R x : K) : Prop := 0 < x ∧ x ≤ R

structure Transport (R : K) (g : Ops K) : Prop where
  meet : ∀ {x y}, Valid R x → Valid R y → Valid R (g.meet x y)
  join : ∀ {x y}, Valid R x → Valid R y → Valid R (g.join x y)
  meet_le : ∀ {x y t}, Valid R x → Valid R y → x ≤ t → y ≤ t →
    2 * g.meet x y ≤ t + 2 * (1 / R)
  join_le : ∀ {x y}, Valid R x → Valid R y → g.join x y ≤ x + y + 1 / R
  finish : ∀ {x y}, Valid R x → Valid R y → (x < 1 ∨ y < 1) → g.meet x y < 1

end CCV.Pressure
