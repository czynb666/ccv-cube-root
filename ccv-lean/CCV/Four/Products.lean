import CCV.Capacity.Products
import CCV.Four.ProdMerge

namespace CCV.Four

open CCV.Capacity

/-- One separate output and a descending pair; `m` need not dominate `F`. -/
theorem products_three {a b x m F G : Rat}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hm : 0 ≤ m) (_hG : 0 ≤ G)
    (hGF : G ≤ F) (hm₁ : m ≤ x + a) (hF : F ≤ a)
    (hmF : m * F ≤ x * a + a * b) (hFG : F * G ≤ a * b)
    (ht : m * F * G = x * a * b) : Products [a,b,x] [m,F,G] := by
  have e₁ : x + a ≤ elem 1 [a,b,x] := by simp only [elem]; grind
  have e₂ : x * a + a * b ≤ elem 2 [a,b,x] := by
    have := Rat.mul_nonneg hb hx
    simp only [elem]
    grind
  have pM := Rat.le_trans hm₁ e₁
  have pF := Rat.le_trans hF (Rat.le_trans (show a ≤ x + a by grind) e₁)
  have pG := Rat.le_trans hGF pF
  have pMF := Rat.le_trans hmF e₂
  have pMG := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hGF hm) pMF
  have pFG : F * G ≤ elem 2 [a,b,x] := by
    have := Rat.mul_nonneg hx ha
    exact Rat.le_trans hFG (Rat.le_trans (by grind) e₂)
  refine ⟨rfl, ?_, ?_⟩
  · simp only [product]; grind
  · intro ws s hp hl
    cases s <;> rename_i t <;> cases t <;> rename_i u <;> cases u <;>
      rename_i v <;> cases v
    all_goals simp only [List.length_cons, List.length_nil, product, Rat.mul_one,
      ← Rat.mul_assoc] at hp hl ⊢
    all_goals first | assumption | omega

private theorem four_pair {a b c e : Rat}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) :
    a * c ≤ elem 2 [a,b,c,e] := by
  have := Rat.mul_nonneg ha hb
  have := Rat.mul_nonneg hc he
  have := Rat.mul_nonneg ha he
  have := Rat.mul_nonneg hb hc
  have := Rat.mul_nonneg hb he
  simp only [elem]
  grind

private theorem four_triple {a b c e : Rat}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) :
    a * c * (b + e) ≤ elem 3 [a,b,c,e] := by
  have := Rat.mul_nonneg (Rat.mul_nonneg ha hb) he
  have := Rat.mul_nonneg (Rat.mul_nonneg hb hc) he
  simp only [elem]
  grind

/-- Two descending blocks. The second largest entry can be either `B` or `F`;
the leading triple can omit either `B` or `G`. -/
theorem products_four {a b c e A B F G : Rat}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hB : 0 < B) (hG : 0 ≤ G) (hBA : B ≤ A) (hGF : G ≤ F) (hFA : F ≤ A)
    (hA : A ≤ a + c) (hAB : A * B ≤ a * b + c * e + (a + b) * (c + e))
    (hbe : b + e ≤ B) (hABF : A * B * F ≤ a * c * (b + e))
    (ht : A * B * F * G = a * b * c * e) : Products [a,b,c,e] [A,B,F,G] := by
  have nA := Rat.le_trans (Rat.le_of_lt hB) hBA
  have nF := Rat.le_trans hG hGF
  have nac := Rat.mul_nonneg ha hc
  have hAF : A * F ≤ a * c := by
    apply Rat.le_of_mul_le_mul_right _ hB
    have := Rat.mul_le_mul_of_nonneg_left hbe nac
    grind
  have hAFG : A * F * G ≤ a * c * e := by
    apply Rat.le_of_mul_le_mul_right _ hB
    have := Rat.mul_le_mul_of_nonneg_left (show b ≤ B by grind) (Rat.mul_nonneg nac he)
    grind
  have pA : A ≤ elem 1 [a,b,c,e] := by simp only [elem]; grind
  have pB := Rat.le_trans hBA pA
  have pF := Rat.le_trans hFA pA
  have pG := Rat.le_trans hGF pF
  have pAB : A * B ≤ elem 2 [a,b,c,e] := by simp only [elem]; grind
  have pAF := Rat.le_trans hAF (four_pair ha hb hc he)
  have pAG := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hGF nA) pAF
  have pBF := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hBA nF) pAF
  have pBG := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hBA hG) pAG
  have pFG := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hFA hG) pAG
  have e₃ := four_triple ha hb hc he
  have pABF := Rat.le_trans hABF e₃
  have pABG := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hGF
    (Rat.mul_nonneg nA (Rat.le_of_lt hB))) pABF
  have pAFG := Rat.le_trans hAFG (Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_left (show e ≤ b + e by grind) nac) e₃)
  have pBFG := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right hBA nF) hG) pAFG
  refine ⟨rfl, ?_, ?_⟩
  · simp only [product]; grind
  · intro ws s hp hl
    cases s <;> rename_i t <;> cases t <;> rename_i u <;> cases u <;>
      rename_i v <;> cases v <;> rename_i w <;> cases w
    all_goals simp only [List.length_cons, List.length_nil, product, Rat.mul_one,
      ← Rat.mul_assoc] at hp hl ⊢
    all_goals first | assumption | omega

#print axioms products_three
#print axioms products_four

end CCV.Four
