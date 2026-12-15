import CCV.Mantissa.ReprCircuit
import CCV.Sharing.Poly

namespace CCV.Mantissa
open Replay
open Sharing hiding Rep

/-- Read the aligned integer directly from the compiled DAG. -/
theorem compile_alignB_rep {B j d : Nat} {D : Dag} {xs : List Bool} {ak an : Bus} {x : Rat}
    (hk : DivBus D (expWidth j) d ak) (hn : DivBus D B d an)
    (h : Rep B j (busValue D xs (expWidth j) ak) (busValue D xs B an) x) :
    let p := alignB B j ak an
    let z := busValue (compile D p) xs (alignWidth B j) (p D.size).out
    0 < z ∧ z < 2^alignWidth B j ∧ (z : Rat) = x * (2 : Rat)^(B-1+j) := by
  dsimp only
  rw [(compile_alignB hk hn h.1).eq]
  exact ⟨h.align_pos, h.align_lt, h.align.symm⟩

/-- The last mux row is present even for the one-bit exponent at `j = 0`. -/
theorem alignB_addr (B j : Nat) (ak an : Bus) (b i : Nat) :
    (alignB B j ak an b).out i =
      root (b + alignWidth B j + (2*j).log2 * (alignWidth B j * 15) + i*15) 3 := by
  simp only [alignB, seqB, lowB_size, lowN_eq]
  rfl

theorem alignN_poly {B j : Nat → Nat} (hB : Poly B) (hj : Poly j) :
    Poly (fun i => alignN (B i) (j i)) := by
  have h := (Poly.const 2).mul hj
  have hw := hB.add h
  simp only [alignN_eq]
  exact hw.add (h.bits.poly.mul (hw.mul (Poly.const 15)))

theorem alignD_short {j : Nat → Nat} (hj : Poly j) : Short (fun i => alignD (j i)) := by
  have he := ((Poly.const 2).mul hj).bits
  have h2 := he.add he
  have h4 (k : Nat) : k*4 = k+k+(k+k) := by omega
  simp only [alignD_eq, h4]
  exact (Short.const 1).add (h2.add h2)

#print axioms compile_alignB_rep
#print axioms alignB_addr
#print axioms alignN_poly
#print axioms alignD_short

end CCV.Mantissa
