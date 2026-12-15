import CCV.MixedDigits.Budget

namespace CCV.MixedDigits
open Sharing MixedCoefficients.Ports SeriesDag
open Replay (sizeBits)
open MixedSchedule (stages variables)
open MixedInput (inputs ok)
open MixedBridge (precision)
open MixedStatic (Field address)

variable {W n L m P k j : Nat}

theorem Term.opD_cubic (hl : 0 < L) (hw : 2*(W+2)+1 ≤ 2^L) (hn : n ≤ 2^L) :
    Term.opD W n ≤ 98*L^3 := by
  have h1 := zdotD_quadratic (W := W+2) (n := 1) hl
    ((Series.rounds_spec _ _).mpr (by rw [show Series.rounds 1 = 0 by decide]; omega)) (by
      rw [show Series.rounds 1 = 0 by decide]; omega)
  have h2 := zdotD_quadratic (W := W+2) (n := 2) hl
    ((Series.rounds_spec _ _).mpr (by rw [show Series.rounds 2 = 1 by decide]; exact hw)) (by
      rw [show Series.rounds 2 = 1 by decide]; omega)
  have hs := sumD_cubic hl hw hn
  have h3 := Nat.pow_le_pow_right hl (by decide : 2 ≤ 3)
  have h4 : L ≤ L^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right L hl
  have ht : Series.rounds (W+2) ≤ L := (Series.rounds_spec _ _).mpr (by omega)
  unfold Term.opD negD subD plusD mulD
  omega

theorem bodyD_cubic (hl : 0 < L) (hw : 2*(work P k j+2)+1 ≤ 2^L) (m : Nat) :
    bodyD m P k j (work P k j) ≤ (18+levels*98)*L^3 + 288 * sizeBits (inputs m P (k+1)) := by
  have he := Nat.le_trans (Term.limit_base (k+1) j levels)
    (Nat.le_add_left _ (precision P k))
  change k+1+4*j ≤ work P k j at he
  have ht := scaleD_bound (j := j) hl (by omega)
  have ho := Term.opD_cubic (n := k+1) hl hw (by omega)
  rw [bodyD, fieldD, jobsD, ← Nat.add_assoc, Nat.add_mul, Nat.mul_assoc levels]
  exact Nat.add_le_add (Nat.add_le_add ht (Nat.mul_le_mul_left _ ho)) (MixedProbe.delay_le ..)

theorem output_depth : ∃ c, ∀ m P k j, j ≤ stages P →
    totalD m P k j ≤ c * sizeBits (inputs m P (k+1))^3 := by
  obtain ⟨e,he⟩ := charge_bound
  refine ⟨1152+((18+levels*98)*(e+1)^3+288), fun m P k j hj => ?_⟩
  let S := sizeBits (inputs m P (k+1))
  have hs : 0 < S := Nat.succ_pos _
  have h1 : S ≤ S^3 := Nat.le_self_pow (by decide) _
  have h2 := Nat.pow_le_pow_right hs (by decide : 2 ≤ 3)
  rw [totalD, Nat.add_mul]
  refine Nat.add_le_add (Nat.le_trans (MixedInput.latency_le ..) (Nat.mul_le_mul_left _ h2)) ?_
  rw [delay]
  split
  · exact Nat.zero_le _
  next hp =>
    have h0 := he m P k j (Nat.pos_of_ne_zero hp) hj
    have hw : 2*(work P k j+2)+1 ≤ 2^((e+1)*S) :=
      Nat.le_trans (Nat.le_add_left _ (bodyN m P k j (work P k j))) (Nat.le_trans h0
        (Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)) (Replay.polynomial_fit ..)))
    have h := bodyD_cubic (Nat.mul_pos (Nat.succ_pos _) hs) hw m
    rw [Nat.add_mul, Nat.mul_assoc (18+levels*98), ← Nat.mul_pow]
    exact Nat.le_trans h (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left 288 h1))

/-- Bounds all designated output pins, not unused gates of the arithmetic macros. -/
theorem graph_resources : ∃ e c, ∀ m P k j, j ≤ stages P →
    let C := graph m P k j
    let L := inputs m P (k+1)
    C.inputs = L ∧ C.size ≤ (L+2)^e ∧
    ∀ b : Encoding.Extra.Mixed.Data m P (k+1), ok b = true →
    ∀ p, p < variables P (k+1) → ∀ F : Field, F.InRange (variables P (k+1)) →
    ∀ den l, l < precision P k + 2 →
      let a := address (ports m P k j) p F den l
      a < C.size ∧ C.depth a ≤ c*sizeBits L^3 := by
  obtain ⟨e,he⟩ := gate_polynomial
  obtain ⟨c,hc⟩ := output_depth
  refine ⟨e,c,fun m P k j hj => ⟨rfl,he m P k j hj,?_⟩⟩
  intro b hb p hp F hf den l hl
  obtain ⟨ha,hd,_⟩ := graph_bit hb hj hp hf den hl
  exact ⟨ha,Nat.le_trans hd (hc _ _ _ _ hj)⟩

#print axioms Term.opD_cubic
#print axioms output_depth
#print axioms graph_resources
end CCV.MixedDigits
