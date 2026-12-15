import CCV.MixedTail.Graph

namespace CCV.MixedTail.Checks
open Sharing

def read (m L b p w d : Nat) (z old : Series.IVec) (i : Nat) :=
  signedAt (layered m L b p w) (tape m L b w d z old) (outWidth m L b p w)
    (layeredOut m L b p w i)

private theorem read_eq {m L b p w d i : Nat} {z old : Series.IVec}
    (hd : 0 < d) (hu : d < 2^MixedClear.width (L*m) b)
    (hz : ∀ i, i < L*m → Words.FitsSigned (MixedClear.width (L*m) b) (z i))
    (ho : ∀ i, i < m → Words.FitsSigned w (old i)) (hi : i < m) :
    read m L b p w d z old i = MixedSeries.advance m L d (2^p) z old i :=
  (layered_correct hd hu hz ho i hi).value

private def series : Series.IVec
  | 0 => 6
  | 1 => -12
  | 2 => -256
  | _ => 512

private def saved : Series.IVec := fun i => if i = 0 then 1 else -1

/-- Two successive orders with opposing signs, two lanes, and a nonunit
    denominator. The grid coordinates before rounding are +3/2 and -3/2. -/
theorem two_lanes : read 2 2 0 1 4 2 series saved 0 = 2 ∧ read 2 2 0 1 4 2 series saved 1 = -2 := by
  have hz : ∀ i, i < 2*2 → Words.FitsSigned (MixedClear.width (2*2) 0) (series i) := by
    intro i hi
    rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega with rfl | rfl | rfl | rfl <;>
      unfold Words.FitsSigned <;> decide +kernel
  have ho : ∀ i, i < 2 → Words.FitsSigned 4 (saved i) := by
    intro i _; unfold saved Words.FitsSigned; split <;> decide
  rw [read_eq (by decide) (by decide) hz ho (by decide),
    read_eq (by decide) (by decide) hz ho (by decide)]
  decide +kernel

/-- Zero retained orders must return the old code, including the most
    negative input and `d^0`. -/
theorem empty_orders : read 1 0 0 3 4 15 (fun _ => 0) (fun _ => -8) 0 = -8 := by
  rw [read_eq (by decide) (by decide) (by intro i hi; omega)
    (by intro i _; unfold Words.FitsSigned; decide) (by decide)]
  decide +kernel

/-- The denominator's top bit is set, so reading it as signed would be wrong. -/
theorem zero_width : read 1 1 0 3 0 8192 (fun _ => -4096) (fun _ => 0) 0 = -1 := by
  rw [read_eq (by decide) (by decide) (by intro i _; unfold Words.FitsSigned; decide)
    (by intro i _; unfold Words.FitsSigned; decide) (by decide)]
  decide +kernel

#print axioms two_lanes
#print axioms empty_orders
#print axioms zero_width

end CCV.MixedTail.Checks
