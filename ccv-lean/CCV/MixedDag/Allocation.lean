import CCV.MixedDag.Ports
import CCV.MixedDag.Cost

namespace CCV.MixedDag
open Sharing Series SeriesDag MixedSeries

theorem doubleB_size (W n : Nat) (A : Matrix) (z : Bus) (r b : Nat) :
    (doubleB W n A z r b).size = doubleN W n r := by
  induction r with
  | zero => simp only [doubleB, seqB, zlitB, parB, pureB, doubleN, Nat.zero_mul, Nat.add_zero, Nat.mul_one]
  | succ r ih =>
    rw [doubleB, seqB]
    change (doubleB W n A z r b).size + dblN W n = _
    rw [ih, doubleN, doubleN, Nat.succ_mul, Nat.add_assoc]

theorem passB_size (W m n : Nat) (p : System Bus) (z : Bus) (a : Lines) (b : Nat) :
    (passB W m n p z a b).size = passN W n := by
  simp only [passB, linB, formB, seqB, parB, doubleB_size, passN, formN, linN]

theorem loopB_size (W m n : Nat) (p : System Bus) (z : Bus) (r b : Nat) :
    (loopB W m n p z r b).size = r * passN W n := by
  induction r with
  | zero => simp only [loopB, pureB, Nat.zero_mul]
  | succ r ih => simp only [loopB, seqB, pureB, ih, passB_size, Nat.succ_mul, Nat.add_zero]

/-- Offsets for the next block can be assigned before any values are known. -/
theorem solveB_size (m n H : Nat) (p : System Bus) (b : Nat) :
    (solveB m n H p b).size = solveN n H := by
  simp only [solveB, seqB, zlitB, parB, Nat.mul_one, loopB_size, solveN]

theorem compactB_size (m n H : Nat) (p : System Bus) (b : Nat) :
    (compactB m n H p b).size = solveN n H := solveB_size _ _ _ _ _

theorem compact_poly {n H : Nat → Nat} {D : Nat → Replay.Dag} (m : Nat → Nat)
    (p : Nat → System Bus) (hn : Poly n) (hh : Poly H) (hd : Poly (fun i => (D i).size)) :
    Poly (fun i => (compile (D i) (compactB (m i) (n i) (H i) (p i))).size) := by
  simp only [compile, extend_size, compactB_size]
  exact hd.add (solveN_poly hn hh)

theorem family_depth {n H : Nat → Nat} (hn : Poly n) (hh : Poly H) :
    ∃ c, ∀ i, solveD (n i) (H i) ≤ c * Replay.sizeBits i ^ 4 := by
  obtain ⟨k,hk⟩ := (hn.add hh).add (Poly.const 2)
  refine ⟨depthConst * k^4, fun i => ?_⟩
  have h : rounds (n i+H i+2) ≤ k*Replay.sizeBits i :=
    (rounds_spec _ _).mpr (Nat.le_trans (hk i) (Replay.polynomial_fit _ _))
  apply Nat.le_trans (solveD_log4 _ _)
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

#print axioms solveB_size
#print axioms compact_poly
#print axioms family_depth

end CCV.MixedDag
