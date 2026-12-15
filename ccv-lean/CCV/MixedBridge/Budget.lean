import CCV.MixedBridge.Step
import CCV.MixedSchedule.BoundsShape
import CCV.MixedCoefficients.Bounds

namespace CCV.MixedBridge
open MixedSchedule Sharing Replay

def shape (P k : Nat) := coords P (k+1) + degree P (k+1) + precision P k +
  MixedSchedule.bits P (k+1) + width P (k+1) + 2

private def cap (j L : Nat) := (L+2)^j

private theorem cap_poly (j : Nat) : Poly (cap j) := ⟨j,fun _ => Nat.le_refl _⟩

theorem shape_bound : ∃ c, ∀ P k L, P ≤ L → k+1 ≤ L → shape P k ≤ (L+2)^c := by
  have hc := MixedCoefficients.entryBits_poly Poly.param (cap_poly 17) (cap_poly 17) (cap_poly 13)
  obtain ⟨c,h⟩ := (((((cap_poly 7).add (cap_poly 18)).add hc).add (cap_poly 17)).add
    (cap_poly 17)).add (Poly.const 2)
  refine ⟨c,?_⟩
  intro P k L hP hk
  have hb := Bounds.dimensions hP hk
  have h1 : coords P (k+1) ≤ cap 7 L := Nat.le_trans (Nat.le_add_right _ 2) hb.coordinates.poly
  have h2 : degree P (k+1) ≤ cap 18 L := Nat.le_trans (Nat.le_add_right _ (1+2)) hb.orders.poly
  have h3 : MixedSchedule.bits P (k+1) ≤ cap 17 L := Nat.le_trans (Nat.le_add_right _ 2) hb.precision.poly
  have h4 : width P (k+1) ≤ cap 17 L := Nat.le_trans (Nat.le_add_right _ 2) hb.word.poly
  have h5 : stages P ≤ cap 13 L := Nat.le_trans (Nat.le_add_right _ (1+2)) hb.steps.poly
  have h6 := MixedCoefficients.entryBits_mono (Nat.le_of_lt hk) h3 h4 h5
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add h1 h2) h6) h3) h4) 2) (h L)

theorem step_budget : ∃ a c, ∀ P k L, P ≤ L → k+1 ≤ L →
    stepN P k ≤ (L+2)^a ∧ stepD P k ≤ c * sizeBits L^4 := by
  obtain ⟨b,hb⟩ := shape_bound
  obtain ⟨u,hu⟩ := MixedTail.codes_polynomial
  refine ⟨b*u,MixedTail.combinedConst*b^4,?_⟩
  intro P k L hP hk
  have h := hb P k L hP hk
  have hr : Series.rounds (shape P k) ≤ b * sizeBits L :=
    (Series.rounds_spec _ _).mpr (Nat.le_trans h (polynomial_fit L b))
  constructor
  · rw [Nat.pow_mul]
    exact Nat.le_trans (hu _ _ _ _ _) (Nat.pow_le_pow_left h u)
  · rw [Nat.mul_assoc,← Nat.mul_pow]
    exact Nat.le_trans (MixedTail.codesD_log4 _ _ _ _ _) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr 4))

/-- Only the block after coefficient generation, charged for all iterations. -/
theorem update_budget : ∃ a c, ∀ P k,
    stages P * stepN P k ≤ (P+(k+1)+2)^a ∧
    stages P * stepD P k ≤ 4096 * Capacity.blocks P * (c * sizeBits (P+(k+1))^4) := by
  obtain ⟨a,c,h⟩ := step_budget
  refine ⟨13+a,c,fun P k => ?_⟩
  have hs : stages P ≤ (P+(k+1)+2)^13 := Nat.le_trans (Nat.le_add_right _ (1+2))
    (Bounds.parameters P (k+1)).steps.poly
  obtain ⟨hn,hd⟩ := h P k (P+(k+1)) (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  rw [Nat.pow_add]
  exact ⟨Nat.mul_le_mul hs hn,Nat.mul_le_mul_left _ hd⟩

#print axioms shape_bound
#print axioms step_budget
#print axioms update_budget

end CCV.MixedBridge
