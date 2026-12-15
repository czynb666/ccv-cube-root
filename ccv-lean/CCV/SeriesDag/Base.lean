import CCV.Series.Main
import CCV.Mantissa.Engine
import CCV.Sharing.Signed

namespace CCV.SeriesDag
open Sharing Series

/-- The integer is a semantic witness, not an argument of the builder. -/
def Z (v : Trace) (ρ : Env) (b d W : Nat) (a : Bus) (z : Int) : Prop :=
  ∃ x, Sharing.Rep v ρ b d W a x ∧ Words.sval ρ W x = z

abbrev Matrix := Nat → Nat → Bus

def ZMat (v : Trace) (ρ : Env) (b d W m n : Nat) (A : Matrix) (X : IMat) : Prop :=
  ∀ i, i < m → ∀ j, j < n → Z v ρ b d W (A i j) (X i j)

/-- Separate masks for the two average operands allow coincident parents. -/
structure Pins where
  plus : Nat → Nat
  minus : Nat → Nat
  inv : Nat → Nat → Nat
  lhs : Nat → Nat → Nat
  rhs : Nat → Nat → Nat

def isPlus : Row → Bool
  | .plus => true
  | _ => false

def isMinus : Row → Bool
  | .minus => true
  | _ => false

def isInv (r : Row) (j : Nat) : Bool := match r with
  | .inv a => decide (a = j)
  | _ => false

def isLhs (r : Row) (j : Nat) : Bool := match r with
  | .avg a _ => decide (a = j)
  | _ => false

def isRhs (r : Row) (j : Nat) : Bool := match r with
  | .avg _ a => decide (a = j)
  | _ => false

structure Knows (v : Trace) (ρ : Env) (b d m : Nat) (p : Pins) (g : Nat → Row) : Prop where
  plus : ∀ i, i < m → Bit v ρ b d (p.plus i) (.lit (isPlus (g i)))
  minus : ∀ i, i < m → Bit v ρ b d (p.minus i) (.lit (isMinus (g i)))
  inv : ∀ i, i < m → ∀ j, j < m → Bit v ρ b d (p.inv i j) (.lit (isInv (g i) j))
  lhs : ∀ i, i < m → ∀ j, j < m → Bit v ρ b d (p.lhs i j) (.lit (isLhs (g i) j))
  rhs : ∀ i, i < m → ∀ j, j < m → Bit v ρ b d (p.rhs i j) (.lit (isRhs (g i) j))

variable {v : Trace} {ρ : Env} {b d b' d' W m n c : Nat} {a : Bus} {z : Int}
  {A : Matrix} {X : IMat} {p : Pins} {g : Nat → Row}

theorem Z.mono (h : Z v ρ b d W a z) (hb : b ≤ b') (hd : d ≤ d') : Z v ρ b' d' W a z := by
  obtain ⟨x,hx,e⟩ := h
  exact ⟨x,hx.mono hb hd,e⟩

theorem ZMat.mono (h : ZMat v ρ b d W m n A X) (hb : b ≤ b') (hd : d ≤ d') :
    ZMat v ρ b' d' W m n A X := fun i hi j hj => (h i hi j hj).mono hb hd

theorem Knows.mono (h : Knows v ρ b d m p g) (hb : b ≤ b') (hd : d ≤ d') :
    Knows v ρ b' d' m p g where
  plus i hi := (h.plus i hi).mono hb hd
  minus i hi := (h.minus i hi).mono hb hd
  inv i hi j hj := (h.inv i hi j hj).mono hb hd
  lhs i hi j hj := (h.lhs i hi j hj).mono hb hd
  rhs i hi j hj := (h.rhs i hi j hj).mono hb hd

theorem parZ {f : Nat → Build Bus} {u : IVec}
    (h : ∀ i, i < n → Spec v (b+i*c) (f i) c (fun r => Z v ρ (b+i*c+c) d W r (u i))) :
    Spec v b (parB n c f) (n*c) (fun r => ∀ i, i < n → Z v ρ (b+n*c) d W (r i) (u i)) := by
  apply Spec.par (fun i a => Z v ρ (b+n*c) d W a (u i))
  intro i hi
  exact (h i hi).map fun _ ha => ha.mono (Mantissa.end_lane hi b c) (Nat.le_refl _)

theorem width_pos (B m : Nat) : 0 < width B m := by unfold width; omega

theorem signed_zero (W : Nat) : Signed W 0 := by
  have := Nat.two_pow_pos (W-1)
  unfold Signed radix
  omega

end CCV.SeriesDag
