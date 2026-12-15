import CCV.MixedKernel.Stage
import CCV.MixedBridge.Budget

namespace CCV.MixedKernel
open CCV.Sharing CCV.MixedSchedule CCV.Replay
open CCV.MixedBridge (precision shape shape_bound)

section Families
variable {B k n : Nat → Nat}

theorem termsN_poly (hb : Poly B) (hn : Poly n) :
    Poly (fun l => termsN (B l) (n l)) := by
  have h := hn.mul (mkernelFromN_poly hb hn)
  exact h.add (hn.mul h)

theorem tableN_poly (hb : Poly B) (hn : Poly n) :
    Poly (fun l => tableN (B l) (n l)) :=
  (mdetN_poly hb hn).add ((minvFromN_poly hb hn).add (termsN_poly hb hn))

theorem rowN_poly (hb : Poly B) (hk : Poly k) : Poly (fun l => rowN (B l) (k l)) :=
  (gridN_poly hb hk).add (tableN_poly hb (hk.add (Poly.const 1)))

end Families

/-- A uniform exponent, independent of both parameters and all word values. -/
theorem row_polynomial : ∃ e, ∀ B k, rowN B k ≤ (B+k+2)^e := by
  obtain ⟨e,he⟩ := MixedTail.envelope (fun b k _ _ _ => rowN b k)
    (fun hb hk _ _ _ => rowN_poly hb hk)
  exact ⟨e, fun B k => he B k 0 0 0⟩

theorem rowD_bound {B k L : Nat} (hl : 0 < L) (hw : 2*(B+2)+1 ≤ 2^L) (hn : k+1 ≤ 2^L) :
    rowD B k ≤ 1218*L^3 := by
  have := gridD_bound hl hw hn
  have := mdetD_bound hl hw hn
  have := minvFromD_bound hl hw hn
  have := mkernelFromD_bound hl hw hn
  unfold rowD tableD
  omega

private theorem shape_le (P k : Nat) : precision P k + k + 2 ≤ shape P k := by
  have h : k+1 ≤ coords P (k+1) := Nat.le_mul_of_pos_left _ (Nat.le_max_left 1 (17*P))
  unfold shape
  omega

/-- Absolute polynomial gate count and cubic log depth for the actual old
    width, including all basis vectors and the full A and Q table. -/
theorem stage_budget : ∃ e c, ∀ P k L, P ≤ L → k+1 ≤ L →
    stageN P k ≤ (L+2)^e ∧ stageD P k ≤ c * sizeBits L ^ 3 := by
  obtain ⟨b,hb⟩ := shape_bound
  obtain ⟨u,hu⟩ := row_polynomial
  refine ⟨b*u,1218*(b+2)^3,?_⟩
  intro P k L hP hk
  have h := Nat.le_trans (shape_le P k) (hb P k L hP hk)
  have hr : 0 < sizeBits L := Nat.succ_pos _
  have hlog : 4 * (precision P k + k + 2) ≤ 2^((b+2)*sizeBits L) := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans h (polynomial_fit _ _)))
    rw [show (4 : Nat) = 2^2 by decide, ← Nat.pow_add, Nat.add_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  constructor
  · rw [Nat.pow_mul]
    exact Nat.le_trans (hu _ _) (Nat.pow_le_pow_left h u)
  · rw [Nat.mul_assoc, ← Nat.mul_pow]
    exact rowD_bound (Nat.mul_pos (Nat.succ_pos _) hr) (by omega) (by omega)

#print axioms rowN_poly
#print axioms row_polynomial
#print axioms rowD_bound
#print axioms stage_budget

end CCV.MixedKernel
