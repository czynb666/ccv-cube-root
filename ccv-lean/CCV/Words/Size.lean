import CCV.Words.ScheduleGrid

namespace CCV.Words.Schedule

open Bits

/-- Bound both `divBits W` and the number of leaves in its prefix trees. -/
def capacity (W : Nat) := 2*W * (2*W) * 16

/-- A polynomial block allowance for the component sizes, using only addition and multiplication. -/
def block (N : Nat) :=
  let c := 5*N + 2
  let a := N * (c + 2)
  let m := N * (N + a)
  2 + 4*N + c + a + m

def divPoly (W : Nat) :=
  let p := block (capacity W)
  2*W * (7*p + 2*W*(2*p))

def gridPoly (W : Nat) := divPoly (2*W) + 4 * block (capacity (2*W))

variable {W H t N : Nat}

theorem slots_le (h L J : Nat) : slots h L J ≤ 2^h * (L+J) := by
  rw [slots, Nat.mul_add]
  exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

theorem block_le (hh : 2^H ≤ N) (ht : t ≤ N) :
    2 + 4*t + carrySize H + addSize H t + mulSize H t ≤ block N := by
  have hc : carrySize H ≤ 5*N + 2 := by
    have := slots_le H 2 3
    unfold carrySize
    omega
  have ha : addSize H t ≤ N * (5*N+2+2) := Nat.mul_le_mul ht (Nat.add_le_add_right hc 2)
  have hm := Nat.le_trans (slots_le H t (addSize H t)) (Nat.mul_le_mul hh (Nat.add_le_add ht ha))
  dsimp only [block, mulSize]
  omega

theorem capacity_le (hw : 0 < W) :
    rounds W ≤ 2*W ∧ 2^rounds W ≤ 2*W ∧ 2^height W ≤ capacity W := by
  have h : 2^rounds W ≤ 2*W := (divLength_spec hw).2.1
  have h' (i : Nat) : i < 2^i := by
    induction i with
    | zero => decide
    | succ i ih => rw [Nat.pow_succ]; omega
  refine ⟨Nat.le_trans (Nat.le_of_lt (h' _)) h, h, ?_⟩
  rw [height, Nat.pow_add, Nat.two_mul (rounds W), Nat.pow_add, show 2^4 = 16 by decide]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h h)

theorem block_width (hw : 0 < W) :
    2 + 4*divBits W + carrySize (height W) + addSize (height W) (divBits W) +
      mulSize (height W) (divBits W) ≤ block (capacity W) := by
  have hh := (capacity_le hw).2.2
  exact block_le hh (Nat.le_trans (room' W) hh)

theorem divideSize_le (hw : 0 < W) : divideSize W ≤ divPoly W := by
  obtain ⟨hk, hl, _⟩ := capacity_le hw
  have he := block_width hw
  have hd : doubleSize (height W) (divBits W) ≤ 2 * block (capacity W) := by
    unfold doubleSize
    omega
  have hu := Nat.mul_le_mul hk hd
  apply Nat.le_trans (slots_le _ _ _)
  apply Nat.mul_le_mul hl
  unfold branchSize divisorSize approxSize repairSize selectSize
  omega

theorem nearestSize_le (hw : 0 < W) :
    nearestSize W ≤ divPoly W + 3 * block (capacity W) := by
  have he := block_width hw
  have hd := divideSize_le hw
  unfold nearestSize adjustSize
  omega

theorem gridSize_le (hw : 0 < W) : gridSize W ≤ gridPoly W := by
  have hw' : 0 < 2*W := by omega
  obtain ⟨_, _, hh⟩ := capacity_le hw'
  have hp : 2*W ≤ capacity (2*W) := by
    have := divBits_gt (2*W)
    have := room' (2*W)
    omega
  have ha : 2^rounds (2*W) ≤ capacity (2*W) :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (by unfold height; omega)) hh
  have he := block_le ha hp
  have hn := nearestSize_le hw'
  unfold gridSize gridPoly
  omega

theorem grid_polynomial {r : Bank} {a : Signed} {b g : Word} (hw : 0 < W)
    (ha : Live W a r) (hb : Ready W b r) (hg : Ready W g r) :
    ∃ s, Ext r s ∧ s.length ≤ r.length + gridPoly W ∧ Live (2*W) (grid W a b g) s :=
  (makeGrid ha hb hg).mono (gridSize_le hw)

#print axioms divideSize_le
#print axioms gridSize_le
#print axioms grid_polynomial

end CCV.Words.Schedule
