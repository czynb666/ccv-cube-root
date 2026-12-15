import CCV.Mantissa.ThetaDefs
import CCV.Sharing.Costs

namespace CCV.Mantissa
open Words Words.Bits Sharing Replay

/-- The output is the low part of the divider's final mux, without a copy. -/
def thetaRoot (b w B : Nat) : Bus :=
  let W := thetaWidth w B
  divMuxRoot (b + W + W + W + addN (rounds W) W) (divideN W) W

theorem thetaB_root (w B : Nat) (ax ay : Bus) (b i : Nat) :
    (thetaB w B ax ay b).out i = thetaRoot b w B i := by
  simp only [thetaB, seqB, lowB_size, pushB_size, addB_size, divideB_root,
    lowN_eq, pushN_eq, thetaRoot]

theorem thetaN_formula (w B : Nat) :
    let W := thetaWidth w B
    thetaN w B = 3*W + W * (2^(2 * rounds W + 5) - 1) + divideN W := by
  simp only [thetaN, lowN_eq, pushN_eq, addN, slots, show ∀ n : Nat, n+4+1 = n+5 from fun _ => rfl]
  omega

theorem thetaD_formula (w B : Nat) :
    let W := thetaWidth w B
    thetaD w B = 2 * rounds W + 6 + divideD W := by
  simp only [thetaD, lowD, addD]
  omega

theorem thetaD_cubic (w B : Nat) :
    thetaD w B ≤ 584 * rounds (thetaWidth w B) ^ 3 := by
  rw [thetaD_formula]
  generalize thetaWidth w B = W
  have hr : 0 < rounds W := Nat.succ_pos _
  have h := Nat.pow_le_pow_right hr (show 1 ≤ 3 by decide)
  rw [Nat.pow_one] at h
  have := divideD_cubic W
  omega

/-- The padded divider word and its double-width product tree. -/
theorem theta_widths (w B : Nat) :
    let W := thetaWidth w B
    w < W ∧ B < W ∧ W < divBits W ∧ 2*divBits W ≤ 10*(W*W) ∧
      2*divBits W ≤ 2^height W := by
  intro W
  have hw : w < W := by unfold W thetaWidth; omega
  have hb : B < W := by unfold W thetaWidth; omega
  have h := divBits_le (show 0 < W by omega)
  exact ⟨hw, hb, Nat.lt_trans (Nat.lt_succ_self _) (divBits_gt W), by omega, room W⟩

theorem thetaN_poly {w B : Nat → Nat} (hw : Poly w) (hB : Poly B) :
    Poly (fun i => thetaN (w i) (B i)) := by
  have h := (hw.add hB).add (Poly.const 1)
  exact h.resized.add (h.resized.add (h.resized.add ((h.adder h.bits).add h.division)))

theorem thetaDag_poly {w B : Nat → Nat} {G : Nat → Dag} (hw : Poly w) (hB : Poly B)
    (hg : Poly (fun i => (G i).size)) (ax ay : Nat → Bus) :
    Poly (fun i => (compile (G i) (thetaB (w i) (B i) (ax i) (ay i))).size) := by
  simp only [compile, extend_size, thetaB_size]
  exact hg.add (thetaN_poly hw hB)

#print axioms thetaB_root
#print axioms thetaN_formula
#print axioms thetaD_formula
#print axioms thetaD_cubic
#print axioms theta_widths
#print axioms thetaN_poly
#print axioms thetaDag_poly

end CCV.Mantissa
