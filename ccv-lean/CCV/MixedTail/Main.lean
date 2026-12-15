import CCV.MixedTail.Bank
import CCV.MixedTail.Budget
import CCV.MixedTail.Physical
import CCV.MixedTail.Checks

namespace CCV.MixedTail
open Sharing MixedSeries
open Series (rounds)
open MixedDag (Lines ZVec)
open MixedClear (U width Inputs Port runN)

/-- The program depends on the shape and earlier addresses only. It can be
    appended at any offset; no supplied bounds on intermediate values. -/
theorem advance_build : ∃ k, ∀ m L b p w s (a : Bus) (zs os : Lines),
    let f := advanceB m L b p w a zs os
    let x := m+L+b+p+w+2
    (f s).size = advanceN m L b p w ∧ (f s).out = ports m L b p w s ∧
    advanceN m L b p w ≤ x^k ∧ outWidth m L b p w ≤ x^k ∧
    ∀ v ρ h d z old, 0 < d → U v ρ s h (width (L*m) b) a d →
      ZVec v ρ s h (MixedBridge.bits (L*m) b+2) (L*m) zs z → ZVec v ρ s h w m os old →
      Spec v s f (advanceN m L b p w) (fun r =>
        ZVec v ρ (s+advanceN m L b p w) (h+depthConst * rounds x^3) (outWidth m L b p w) m r
          (advance m L d (2^p) z old)) := by
  obtain ⟨u,hu⟩ := advance_polynomial
  obtain ⟨t,ht⟩ := width_polynomial
  refine ⟨max u t,?_⟩
  intro m L b p w s a zs os f x
  have hx : 0 < x := Nat.succ_pos _
  refine ⟨advanceB_size ..,advanceB_out ..,
    Nat.le_trans (hu m L b p w) (Nat.pow_le_pow_right hx (Nat.le_max_left _ _)),
    Nat.le_trans (ht m L b p w) (Nat.pow_le_pow_right hx (Nat.le_max_right _ _)),?_⟩
  intro v ρ h d z old hd ha hz ho
  exact (advance_spec (p := p) hd ha hz ho).map fun _ hr =>
    hr.mono (Nat.le_refl _) (Nat.add_le_add_left (advanceD_log3 m L b p w) h)

/-- The whole fraction-to-grid suffix includes the cost of obtaining the
    denominator, clearing the system and solving it by integer doubling. -/
theorem codes_build : ∃ k, ∀ m L b p w s (src : System Port) (os : Lines),
    let f := codesB m L b p w src os
    let x := m+L+b+p+w+2
    (f s).size = codesN m L b p w ∧ (f s).out = ports m L b p w (s+runN (L*m) b) ∧
    codesN m L b p w ≤ x^k ∧
    ∀ v ρ h R F old, MixedBridge.SmallInput (L*m) b R → Presents (L*m) R F → Ordered m (L*m) F →
      Inputs v ρ s h (L*m) b src R → ZVec v ρ s h w m os old →
      Spec v s f (codesN m L b p w) (fun r =>
        ZVec v ρ (s+codesN m L b p w) (h+combinedConst * rounds x^4) (outWidth m L b p w) m r
          (MixedBridge.codes m L (2^p) R old)) := by
  obtain ⟨k,hk⟩ := codes_polynomial
  refine ⟨k,?_⟩
  intro m L b p w s src os f x
  refine ⟨codesB_size ..,codesB_out ..,hk m L b p w,?_⟩
  intro v ρ h R F old hb hr hf hs ho
  exact (codes_spec (p := p) hb hr hf hs ho).map fun _ hy =>
    hy.mono (Nat.le_refl _) (Nat.add_le_add_left (codesD_log4 m L b p w) h)

/-- Standalone form, with a physical depth bound including unused gates. -/
theorem advance_dag : ∃ k, ∀ m L b p w,
    let C := layered m L b p w
    let B := width (L*m) b
    let x := m+L+b+p+w+2
    C.inputs = B+L*m*B+m*w ∧ C.size ≤ x^k ∧
    (∀ i, i < C.size → C.depth i ≤ depthConst * rounds x^3) ∧
    (∀ i, i < m → DivBus C (outWidth m L b p w) (advanceD m L b p w) (layeredOut m L b p w i)) ∧
    ∀ d z old, 0 < d → d < 2^B → (∀ i, i < L*m → Words.FitsSigned B (z i)) →
      (∀ i, i < m → Words.FitsSigned w (old i)) →
      (tape m L b w d z old).length = C.inputs ∧
      ∀ i, i < m → signedAt C (tape m L b w d z old) (outWidth m L b p w) (layeredOut m L b p w i) =
        advance m L d (2^p) z old i := by
  obtain ⟨k,hk⟩ := layered_budget
  refine ⟨k,?_⟩
  intro m L b p w C B x
  obtain ⟨he,hs,hh⟩ := hk m L b p w
  refine ⟨he,hs,hh,fun _ hi => layered_bus L b p w hi,?_⟩
  intro d z old hd hu hz ho
  exact ⟨(tape_length ..).trans he.symm,fun i hi => (layered_correct hd hu hz ho i hi).value⟩

#print axioms advance_build
#print axioms advance_dag
#print axioms codes_build
#print axioms advance_as
#print axioms compile_advance
#print axioms from_answer
#print axioms codes_exact
#print axioms compile_codes
#print axioms bank_spec
#print axioms Checks.two_lanes
#print axioms Checks.empty_orders
#print axioms Checks.zero_width

end CCV.MixedTail
