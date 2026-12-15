import CCV.Slots.Equations
import CCV.MixedSeries.System

namespace CCV.MixedTensor

open CCV.Spin CCV.Spin.Coordinates CCV.Slots CCV.Slots.Mix
open CCV.Series (Seq rs)

variable {n k : Nat}

/-- Coordinate zero is scalar; the final, dependent vector entry is omitted. -/
def coord (X : Mat (k+1)) : Seq
  | 0 => X.a
  | j+1 => if h : j < k then X.z (Fin.castSucc (⟨j,h⟩ : Fin k)) else 0

def basis (k c : Nat) : Mat (k+1) :=
  decode (k := k) (if c = 0 then 1 else 0, fun i => if c = i.val+1 then 1 else 0)

structure Lin (f : Mat n → Rat) : Prop where
  add : ∀ X Y, f (Spin.add X Y) = f X + f Y
  scl : ∀ t X, f (Spin.scl t X) = t * f X

theorem coord_add (X Y : Mat (k+1)) (c : Nat) : coord (add X Y) c = coord X c + coord Y c := by
  cases c with
  | zero => rfl
  | succ c =>
    simp only [coord, add, Four.plus]
    split
    · rfl
    · exact (Rat.add_zero _).symm

theorem coord_scl (t : Rat) (X : Mat (k+1)) (c : Nat) : coord (scl t X) c = t * coord X c := by
  cases c with
  | zero => rfl
  | succ c =>
    simp only [coord, scl, Four.scale]
    split
    · rfl
    · exact (Rat.mul_zero _).symm

def kernel (p H V : Mat n) := linv p (scl (-1) (jordan H V))

/-- Insert a contiguous slice of length w into a global vector. -/
def block (w s : Nat) (f : Seq) (j : Nat) : Rat :=
  if s ≤ j ∧ j < s+w then f (j-s) else 0

/-- The two starts may depend on the convolution summand. -/
def pairs (w t : Nat) (s u : Nat → Nat) (f : Nat → Nat → Rat) (j l : Nat) : Rat :=
  rs t fun b => block w (s b) (fun c => block w (u b) (f c) l) j

end CCV.MixedTensor
