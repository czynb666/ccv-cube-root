import CCV.Words.Grid

namespace CCV.Words.Bits

variable {W d : Nat} {x y b g : Word}

theorem layer_le (W : Nat) : layer (height W) ≤ 117 * (rounds W * rounds W) := by
  have hk : 0 < rounds W := Nat.succ_pos _
  have hh : height W ≤ 6 * rounds W := by unfold height; omega
  have hp := Nat.mul_le_mul hh (show 2 * height W + 4 ≤ 16 * rounds W by omega)
  rw [Nat.mul_mul_mul_comm 6 _ 16] at hp
  have := Nat.le_mul_of_pos_right (rounds W) hk
  unfold layer
  omega

theorem nearestDepth_le (W : Nat) : nearestDepth W ≤ 1641 * rounds W ^ 3 := by
  have hk : 0 < rounds W := Nat.succ_pos _
  have h2 : rounds W ≤ rounds W * rounds W := Nat.le_mul_of_pos_right _ hk
  have h3 : rounds W * rounds W ≤ rounds W * (rounds W * rounds W) :=
    Nat.mul_le_mul_left _ h2
  have hl := layer_le W
  have hp := Nat.mul_le_mul_left (rounds W) hl
  rw [Nat.mul_left_comm (rounds W) 117] at hp
  rw [nearestDepth, divideDepth, Nat.mul_left_comm (rounds W) 2, Nat.pow_succ,
    Nat.pow_two, Nat.mul_assoc (rounds W)]
  omega

theorem gridDepth_le (W : Nat) : gridDepth W ≤ 1648 * rounds (2*W) ^ 3 := by
  let k := rounds (2*W)
  have hk : 0 < k := Nat.succ_pos _
  have h2 : k ≤ k * k := Nat.le_mul_of_pos_right _ hk
  have h3 : k * k ≤ k^3 := by
    rw [Nat.pow_succ, Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ hk
  have hp := Nat.mul_le_mul_left k (show 2*k+4 ≤ 6*k by omega)
  rw [Nat.mul_left_comm k 6] at hp
  have hn : nearestDepth (2*W) ≤ 1641 * k^3 := nearestDepth_le _
  change 1 + k*(2*k+4) + nearestDepth (2*W) ≤ 1648 * k^3
  omega

theorem divide_cubic (hx : Shallow W x d) (hy : Shallow W y d) :
    Shallow W (divide W x y) (d + 1641 * rounds W ^ 3) := by
  have h := nearestDepth_le W
  unfold nearestDepth at h
  exact (divide_depth hx hy).mono (by omega)

theorem grid_cubic {a : Signed} (ha : Signed.Bounded W a d) (hb : Shallow W b d)
    (hg : Shallow W g d) : Signed.Bounded (2*W) (grid W a b g) (d + 1648 * rounds (2*W) ^ 3) := by
  have he := grid_depth ha hb hg
  have h := Nat.add_le_add_left (gridDepth_le W) d
  exact ⟨Nat.le_trans he.1 h, he.2.mono h⟩

/-- Width of a single full product, not the number of gates in a level. -/
theorem product_width (hw : 0 < W) : 2 * divBits W ≤ 10 * (W*W) := by
  have := divBits_le hw
  omega

theorem grid_width (hw : 0 < W) :
    2*W ≤ divBits (2*W) ∧ 2 * divBits (2*W) ≤ 40 * (W*W) := by
  have := divBits_gt (2*W)
  have hp := product_width (show 0 < 2*W by omega)
  rw [Nat.mul_mul_mul_comm 2 W 2 W] at hp
  omega

#print axioms divide_cubic
#print axioms grid_cubic
#print axioms grid_width

end CCV.Words.Bits
