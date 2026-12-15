import CCV.MixedGraph.Size

namespace CCV.MixedGraph
open MixedSchedule MixedBridge
open MixedInput (inputs)
open MixedCoefficients.Ports (plusD sumD sumD_cubic)
open Replay (sizeBits polynomial_fit)

private theorem fourth {m L p : Nat} (hm : m ≤ L) (hp : p ≤ 4) :
    sizeBits m ^ p ≤ sizeBits L ^ 4 := by
  have h : sizeBits m ≤ sizeBits L := (Nat.log2_lt (by omega : m+2 ≠ 0)).mpr
    (Nat.lt_of_le_of_lt (Nat.add_le_add_right hm 2) Nat.lt_log2_self)
  exact Nat.le_trans (Nat.pow_le_pow_left h p) (Nat.pow_le_pow_right (Nat.succ_pos _) hp)

private theorem merge_depth {a B L : Nat} (hb : B+2 ≤ (L+2)^a) :
    plusD B ≤ (30*(a+2)^3) * sizeBits L ^ 4 := by
  have hw : 2*(B+2)+1 ≤ 2^((a+2)*sizeBits L) := by
    apply Nat.le_trans _ (polynomial_fit L (a+2))
    rw [Nat.pow_add]
    have h := Nat.mul_le_mul hb (Nat.pow_le_pow_left (by omega : 2 ≤ L+2) 2)
    omega
  have h := sumD_cubic (L := (a+2)*sizeBits L) (n := 2)
    (Nat.mul_pos (by omega) (Nat.succ_pos _)) hw (by omega)
  rw [sumD, show Series.rounds 2 = 1 by decide, Nat.one_mul, Nat.mul_pow, ← Nat.mul_assoc] at h
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (fourth (Nat.le_refl _) (by decide)))

theorem coefficient_depth : ∃ c, ∀ m P k L, P ≤ L → k+1 ≤ L → inputs m P (k+1) ≤ L →
    produceD m P k ≤ c * sizeBits L ^ 4 := by
  obtain ⟨a,ha⟩ := shape_bound
  obtain ⟨_,r,hr⟩ := MixedInvRoute.route_budget
  refine ⟨288+r+30*(a+2)^3,?_⟩
  intro m P k L ht hk hl
  have hw := Nat.le_trans (show precision P k + 2 ≤ shape P k by unfold shape; omega) (ha P k L ht hk)
  have hs := fourth hl (by decide : 1 ≤ 4)
  rw [Nat.pow_one] at hs
  rw [produceD, Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.le_trans (MixedStatic.staticD_log m P k) (Nat.mul_le_mul_left _ hs))
    (Nat.le_trans (hr m P k).2 (Nat.mul_le_mul_left _ (fourth hl (Nat.le_refl 4))))) (merge_depth hw)

private theorem overhead {x c m L p : Nat} (P : Nat) (h : x ≤ c * sizeBits m ^ p)
    (hm : m ≤ L) (hp : p ≤ 4) : x ≤ Capacity.blocks P * (c * sizeBits L ^ 4) :=
  Nat.le_trans (Nat.le_trans h (Nat.mul_le_mul_left _ (fourth hm hp)))
    (Nat.le_mul_of_pos_left _ (Capacity.blocks_pos P))

theorem graph_depth : ∃ c, ∀ m P k L, P ≤ L → k+1 ≤ L → inputs m P (k+1) ≤ L →
    limit m P k ≤ Capacity.blocks P * (c * sizeBits L ^ 4) := by
  obtain ⟨g,hg⟩ := coefficient_depth
  obtain ⟨_,u,hu⟩ := step_budget
  refine ⟨1152+(MixedBoot.depthConst+4096*(g+u)+500),?_⟩
  intro m P k L ht hk hl
  have hloop : roundsD m P k ≤ Capacity.blocks P * (4096*(g+u) * sizeBits L ^ 4) := by
    rw [roundsD,stages, Nat.mul_assoc 4096, Nat.mul_left_comm 4096,
      Nat.mul_assoc 4096, Nat.add_mul]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.add_le_add (hg m P k L ht hk hl) (hu P k L ht hk).2))
  rw [limit, delay, Nat.add_mul, Nat.mul_add, Nat.add_mul (MixedBoot.depthConst + _),
    Nat.mul_add (Capacity.blocks P) ((_ + _) * _), Nat.add_mul MixedBoot.depthConst,
    Nat.mul_add (Capacity.blocks P) (MixedBoot.depthConst * _)]
  exact Nat.add_le_add (overhead P (Nat.le_refl (baseDepth m P (k+1))) hl (by decide))
    (Nat.add_le_add (Nat.add_le_add (overhead P (MixedBoot.cubic m P (k+1)) hl (by decide)) hloop)
      (overhead P (MixedOut.depth_le m P (k+1)) hl (by decide)))

/-- Both constants precede the dimensions and all record data. The length of
    the optional read-only assignment table has a fixed polynomial cap. -/
theorem budget (a : Nat) : ∃ e c, ∀ m P k (hn : 3 ≤ k+1), m ≤ (P+(k+1)+2)^a →
    (net hn m P).size ≤ (P+(k+1)+2)^e ∧
    limit m P k ≤ Capacity.blocks P * (c * sizeBits (P+(k+1)) ^ 4) := by
  obtain ⟨s,hs⟩ := graph_polynomial
  obtain ⟨d,hd⟩ := graph_depth
  let r := (a+2)*16
  refine ⟨r*s, d*r^4, ?_⟩
  intro m P k hn hm
  let L := max (P+(k+1)) (inputs m P (k+1))
  have hL : L+2 ≤ (P+(k+1)+2)^r := envelope a m P (k+1) hm
  have hlog : sizeBits L ≤ r * sizeBits (P+(k+1)) := by
    have h : Bounds.Bound (P+(k+1)) 0 r L := by simpa [Bounds.Bound] using hL
    simpa only [Nat.zero_add] using h.log (by unfold r; omega)
  have ht : P ≤ L := by unfold L; omega
  have hk : k+1 ≤ L := by unfold L; omega
  have hl : inputs m P (k+1) ≤ L := Nat.le_max_right _ _
  constructor
  · rw [Nat.pow_mul]
    exact Nat.le_trans (hs m P k L hn ht hk hl) (Nat.pow_le_pow_left hL s)
  · rw [Nat.mul_assoc d, ← Nat.mul_pow]
    exact Nat.le_trans (hd m P k L ht hk hl)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog 4)))

#print axioms coefficient_depth
#print axioms graph_depth
#print axioms budget

end CCV.MixedGraph
