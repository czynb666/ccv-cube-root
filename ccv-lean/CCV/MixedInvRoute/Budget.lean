import CCV.MixedInvRoute.Route
import CCV.MixedKernel.Cost
import CCV.MixedSchedule.Bounds

namespace CCV.MixedInvRoute
open Sharing MixedSchedule
open MixedBridge (precision shape shape_bound)
open MixedInput (inputs)
open Replay (sizeBits)

private def power (e l : Nat) := (l+2)^e
private theorem power_poly (e : Nat) : Poly (power e) := ⟨e,fun _ => Nat.le_refl _⟩

/-- One exponent for all arities, queries, stages and input contents. The two
    selection layers use the tape width and the fraction width respectively. -/
theorem kernel_budget : ∃ e c, ∀ P k L, P ≤ L → k+1 ≤ L →
    kernelN P k ≤ (L+2)^e ∧ kernelD P k ≤ c * sizeBits L ^ 3 := by
  obtain ⟨a,ha⟩ := shape_bound
  obtain ⟨u,c,hu⟩ := MixedKernel.stage_budget
  have safe := (Poly.const 2).add (Poly.param.mul ((power_poly 17).mul (Poly.const 15)))
  have mask := (power_poly a).mul (Poly.const 30)
  obtain ⟨e,he⟩ := safe.add ((power_poly u).add mask)
  refine ⟨e,c+8,?_⟩
  intro P k L hp hk
  obtain ⟨hN,hD⟩ := hu P k L hp hk
  constructor
  · have hw : width P (k+1) ≤ power 17 L :=
      Nat.le_trans (Nat.le_add_right _ 2) (Bounds.dimensions hp hk).word.poly
    have hb : precision P k + 2 ≤ power a L :=
      Nat.le_trans (show precision P k + 2 ≤ shape P k by unfold shape; omega) (ha P k L hp hk)
    rw [kernelN, safeN_eq, maskN_eq]
    exact Nat.le_trans (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul hk (Nat.mul_le_mul_right 15 hw)) 2)
      (Nat.add_le_add hN (Nat.mul_le_mul_right 30 hb))) (he L)
  · have := safeD_bound
    have := maskD_bound
    have : 0 < sizeBits L ^ 3 := Nat.pow_pos (Nat.succ_pos _)
    rw [kernelD, Nat.add_mul]
    omega

set_option exponentiation.threshold 640 in
/-- For nonempty inputs the description itself pays for every dimension.
    Empty descriptions use only the two shared literals. -/
theorem route_cubic : ∃ e c, ∀ m P k,
    let L := inputs m P (k+1)
    routeN m P k ≤ (L+2)^e ∧ routeD m P k ≤ c * sizeBits L ^ 3 := by
  obtain ⟨a,c,h⟩ := kernel_budget
  obtain ⟨e,he⟩ := (Poly.const 2).add ((power_poly 612).add (power_poly a))
  refine ⟨e,288+c,?_⟩
  intro m P k L
  rw [routeN, routeD]
  split
  · exact ⟨Nat.le_trans (Nat.le_add_right ..) (he L), Nat.zero_le _⟩
  next hz =>
    have hl : m+P+(k+1) ≤ L := (Bounds.nonempty m (k+1) (Nat.pos_of_ne_zero hz)).1
    obtain ⟨hN,hD⟩ := h P k L (by omega) (by omega)
    obtain ⟨hn,hd⟩ := MixedProbe.resources m P (k+1)
    refine ⟨Nat.le_trans (Nat.add_le_add hn hN) (Nat.le_trans (Nat.le_add_left _ 2) (he L)),?_⟩
    have hs := Nat.pow_le_pow_right (show 0 < sizeBits L from Nat.succ_pos _) (by decide : 1 ≤ 3)
    rw [Nat.pow_one] at hs
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.le_trans hd (Nat.mul_le_mul_left _ hs)) hD

theorem route_budget : ∃ e c, ∀ m P k,
    let L := inputs m P (k+1)
    routeN m P k ≤ (L+2)^e ∧ routeD m P k ≤ c * sizeBits L ^ 4 := by
  obtain ⟨e,c,h⟩ := route_cubic
  refine ⟨e,c,fun m P k => ?_⟩
  obtain ⟨hn,hd⟩ := h m P k
  exact ⟨hn,Nat.le_trans hd (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 3 ≤ 4)))⟩

#print axioms kernel_budget
#print axioms route_cubic
#print axioms route_budget

end CCV.MixedInvRoute
