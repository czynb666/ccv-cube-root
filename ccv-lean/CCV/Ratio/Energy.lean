import CCV.Ratio.Base

namespace CCV.Ratio

variable {B : Nat} {q : Rat}

private theorem square_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -a := by grind
    have := Rat.mul_nonneg hn hn
    grind

theorem N_nonneg (B : Nat) (x : Vec) : 0 ≤ N B x := by
  have h : 0 ≤ rs (B+1) (fun i => x.xs i * x.xs i) :=
    rs_nonneg fun i _ => square_nonneg (x.xs i)
  have hs := square_nonneg x.star
  unfold N
  grind

private theorem rs_sub (n : Nat) (f g : Seq) :
    rs n (fun i => f i - g i) = rs n f - rs n g := by
  induction n with
  | zero => simp only [rs_zero]; grind
  | succ n ih => rw [rs_succ, ih, rs_succ n f, rs_succ n g]; grind

-- One summand of F, including the case of the star coordinate.
private def summand (x y : Rat) : Rat := x * y - 2 * ((y - x) * (y - x))

private theorem F_sum (B : Nat) (x y : Vec) :
    F B x y = rs (B+1) (fun i => summand (x.xs i) (y.xs i)) + summand x.star y.star := by
  simp only [F, N, subV, summand, rs_sub, rs_mul]
  grind

theorem F_same {x y z : Vec} (h : Same B y z) : F B x y = F B x z := by
  rw [F_sum, F_sum, h.2]
  congr 1
  apply rs_congr
  intro i hi
  rw [h.1 i (Nat.le_of_lt_succ hi)]

private theorem summand_symm (x y : Rat) : summand x y = summand y x := by
  unfold summand
  grind

theorem F_symm (B : Nat) (x y : Vec) : F B x y = F B y x := by
  rw [F_sum, F_sum, summand_symm x.star y.star]
  congr 1
  apply rs_congr
  exact fun i _ => summand_symm (x.xs i) (y.xs i)

private theorem summand_add (x z : Rat) :
    4 * summand x (x + z) =
      3 * (x * x - 4 * (z * z)) + (x + (z + z)) * (x + (z + z)) := by
  unfold summand
  grind

theorem F_add_identity (B : Nat) (x z : Vec) :
    4 * F B x (addV x z) =
      3 * (N B x - 4 * N B z) + N B (addV x (addV z z)) := by
  rw [F_sum, Rat.mul_add, ← rs_mul]
  simp only [addV, summand_add, rs_add, rs_sub, rs_mul, N]
  grind

theorem F_add_nonneg {x z : Vec} (h : 4 * N B z ≤ N B x) :
    0 ≤ F B x (addV x z) := by
  have he := F_add_identity B x z
  have hn := N_nonneg B (addV x (addV z z))
  grind

private theorem summand_mix (q x y z : Rat) :
    summand x (mix q y z) =
      q * summand x y + (1 - q) * summand x z + 2 * q * (1 - q) * ((y - z) * (y - z)) := by
  unfold summand mix
  grind

theorem F_mix_identity (B : Nat) (q : Rat) (x y z : Vec) :
    F B x (mixV q y z) = q * F B x y + (1 - q) * F B x z +
      2 * q * (1 - q) * N B (subV y z) := by
  simp only [F_sum, mixV, blend, summand_mix, rs_add, rs_mul, N, subV]
  grind

theorem F_mix_nonneg {x y z : Vec} (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (hy : 0 ≤ F B x y) (hz : 0 ≤ F B x z) : 0 ≤ F B x (mixV q y z) := by
  rw [F_mix_identity]
  have hq : 0 ≤ 1 - q := by grind
  have hy' := Rat.mul_nonneg h0 hy
  have hz' := Rat.mul_nonneg hq hz
  have hc := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) h0) hq
  have hd := Rat.mul_nonneg hc (N_nonneg B (subV y z))
  grind

#print axioms N_nonneg
#print axioms F_same
#print axioms F_symm
#print axioms F_add_identity
#print axioms F_add_nonneg
#print axioms F_mix_identity
#print axioms F_mix_nonneg

end CCV.Ratio
