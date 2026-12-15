import CCV.Ratio.Rows
import CCV.Ratio.Conv
import CCV.Ratio.Star
import CCV.Ratio.Energy

namespace CCV.Ratio

variable {B : Nat} {c d : Seq} {s t q : Rat} {x y : Vec}

theorem proj_congr (h : Same B x y) : proj B x = proj B y := by
  unfold proj
  rw [h.2]
  congr 1
  apply rs_congr
  intro k hk
  rw [h.1 k (Nat.le_of_lt_succ hk)]

/-- No entry beyond B affects even the last slot. -/
theorem T_congr (h : Agree B c d) (hx : Same B x y) :
    Same B (T B c s x) (T B d s y) := by
  apply same_of_proj
  · intro k hk
    change conv (scaled c) x.xs k = conv (scaled d) y.xs k
    apply rs_congr
    intro i hi
    rw [scaled, scaled, h i (Nat.le_trans (Nat.le_of_lt_succ hi) hk),
      hx.1 (k-i) (Nat.le_trans (Nat.sub_le _ _) hk)]
  · rw [proj_T, proj_T, proj_congr hx]

theorem T_inverse (hc : c 0 = 1) (hr : Recip B c d) (hs : 0 < s) (x : Vec) :
    Same B (T B c s (T B d (1/s) x)) x := by
  refine same_of_proj (conv_inverse hc hr x.xs) ?_
  rw [proj_T, proj_T, ← Rat.mul_assoc, Rat.div_def, Rat.one_mul,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt hs), Rat.one_mul]

theorem T_minus (B : Nat) (x : Vec) : Same B (T B pos (9/8) (T B neg (8/9) x)) x := by
  rw [show (8/9 : Rat) = 1/(9/8) by decide +kernel]
  exact T_inverse rfl (recip_neg B) (by decide +kernel) x

private theorem proj_mix (B : Nat) (q : Rat) (x y : Vec) :
    proj B (mixV q x y) = mix q (proj B x) (proj B y) := by
  have eq (a b d : Rat) : a * mix q b d = q * (a*b) + (1-q) * (a*d) := by
    unfold mix; grind
  simp only [proj, mixV, blend, eq, rs_add, rs_mul]
  unfold mix
  grind

theorem T_mix (B : Nat) (c d : Seq) (q s t : Rat) (x : Vec) :
    Same B (T B (blend q c d) (mix q s t) x) (mixV q (T B c s x) (T B d t x)) := by
  apply same_of_proj
  · intro k _
    change conv (scaled (blend q c d)) x.xs k =
      mix q (conv (scaled c) x.xs k) (conv (scaled d) x.xs k)
    rw [conv, mix, conv, conv, ← rs_mul, ← rs_mul, ← rs_add]
    apply rs_congr
    intro i _
    simp only [scaled, blend, mix]
    grind
  · rw [proj_T, proj_mix, proj_T, proj_T]
    unfold mix
    grind

structure Stable (B : Nat) (c : Seq) (s : Rat) : Prop where
  constant : c 0 = 1
  lo : 8/9 ≤ s
  hi : s ≤ 9/8
  energy : ∀ x, 0 ≤ F B x (T B c s x)

theorem Stable.congr (e : Agree B d c) (h : Stable B c s) : Stable B d s := by
  refine ⟨(e 0 (Nat.zero_le _)).trans h.constant, h.lo, h.hi, fun x => ?_⟩
  have hx : Same B x x := ⟨fun _ _ => rfl, rfl⟩
  rw [F_same (T_congr e hx)]
  exact h.energy x

theorem stable_plus (B : Nat) : Stable B pos (9/8) := by
  refine ⟨rfl, by decide +kernel, Rat.le_refl, fun x => ?_⟩
  rw [F_same (T_pos B x)]
  exact F_add_nonneg (shift_bound B x)

theorem Stable.inv (h : Stable B c s) (hr : Recip B c d) : Stable B d (1/s) := by
  have hs : 0 < s := Rat.not_le.mp fun he =>
    (by decide +kernel : ¬ (8/9 : Rat) ≤ 0) (Rat.le_trans h.lo he)
  have e : s * (1/s) = 1 := by
    rw [Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel _ (Rat.ne_of_gt hs)]
  refine ⟨hr.1, ?_, ?_, fun x => ?_⟩
  · apply Rat.le_of_mul_le_mul_left _ hs
    rw [e]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h.hi (by decide +kernel))
      (by decide +kernel)
  · apply Rat.le_of_mul_le_mul_left _ hs
    rw [e]
    exact Rat.le_trans (by decide +kernel)
      (Rat.mul_le_mul_of_nonneg_right h.lo (by decide +kernel))
  · have hf := h.energy (T B d (1/s) x)
    rw [F_same (T_inverse h.constant hr hs x), F_symm] at hf
    exact hf

theorem stable_minus (B : Nat) : Stable B neg (8/9) := by
  rw [show (8/9 : Rat) = 1/(9/8) by decide +kernel]
  exact (stable_plus B).inv (recip_neg B)

theorem Stable.avg (h : Stable B c s) (k : Stable B d t) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Stable B (blend q c d) (mix q s t) := by
  have hn := (Rat.le_iff_sub_nonneg _ _).mp h1
  refine ⟨?_, ?_, ?_, fun x => ?_⟩
  · rw [blend, mix, h.constant, k.constant]; grind
  · have ha := Rat.mul_le_mul_of_nonneg_left h.lo h0
    have hb := Rat.mul_le_mul_of_nonneg_left k.lo hn
    unfold mix; grind
  · have ha := Rat.mul_le_mul_of_nonneg_left h.hi h0
    have hb := Rat.mul_le_mul_of_nonneg_left k.hi hn
    unfold mix; grind
  · rw [F_same (T_mix B c d q s t x)]
    exact F_mix_nonneg h0 h1 (h.energy x) (k.energy x)

#print axioms T_congr
#print axioms T_inverse
#print axioms T_minus
#print axioms T_mix
#print axioms stable_plus
#print axioms stable_minus
#print axioms Stable.inv
#print axioms Stable.avg

end CCV.Ratio
