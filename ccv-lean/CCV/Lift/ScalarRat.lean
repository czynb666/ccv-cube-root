import CCV.Lift.ScalarLoss

namespace CCV.Lift.Scalar

/-- A concrete domain for both the exact values and the losses. -/
structure PosRat where
  val : Rat
  pos : 0 < val

namespace PosRat

theorem ext {x y : PosRat} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

private def plus (x y : PosRat) : PosRat := ⟨x.val + y.val, by
  have h : x.val ≤ x.val + y.val := by
    simpa only [Rat.add_zero] using (Rat.add_le_add_left (c := x.val)).mpr (Rat.le_of_lt y.pos)
  exact Rat.not_le.mp (fun k => (Rat.not_le.mpr x.pos) (Rat.le_trans h k))⟩

instance positive : Positive PosRat where
  one := ⟨1, by decide⟩
  inv x := ⟨x.val⁻¹, Rat.inv_pos.mpr x.pos⟩
  add := plus
  mul x y := ⟨x.val * y.val, Rat.mul_pos x.pos y.pos⟩
  le x y := x.val ≤ y.val
  mul_assoc x y z := ext (Rat.mul_assoc x.val y.val z.val)
  mul_comm x y := ext (Rat.mul_comm x.val y.val)
  mul_one x := ext (Rat.mul_one x.val)
  mul_inv x := ext (Rat.mul_inv_cancel x.val (Rat.ne_of_gt x.pos))
  mul_add x y z := ext (Rat.mul_add x.val y.val z.val)
  add_comm x y := ext (Rat.add_comm x.val y.val)
  le_refl _ := Rat.le_refl
  le_trans h k := Rat.le_trans h k
  le_add_left x y := by
    change x.val ≤ x.val + y.val
    simpa only [Rat.add_zero] using (Rat.add_le_add_left (c := x.val)).mpr (Rat.le_of_lt y.pos)
  add_mono h k := Rat.le_trans (Rat.add_le_add_right.mpr h) (Rat.add_le_add_left.mpr k)
  mul_mono x {_ _} h := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt x.pos)

def scale (h : Nat) : PosRat := ⟨(9 / 8 : Rat) ^ h, by
  induction h with
  | zero => rw [Rat.pow_zero]; decide
  | succ n ih => rw [Rat.pow_succ]; exact Rat.mul_pos ih (by decide +kernel)⟩

theorem scale_val (h : Nat) : (scale h).val = (9 / 8 : Rat) ^ h := rfl

open Positive

private theorem two_val : (two : PosRat).val = 2 := by decide +kernel

theorem meet_val (R X Y : PosRat) : (meet R X Y).val =
    X.val * Y.val / (X.val + Y.val) + (2 * R.val)⁻¹ := by
  rw [meet_eq, ← two_val]
  rfl

theorem join_val (R X Y : PosRat) : (join R X Y).val =
    ((X.val + Y.val)⁻¹ + (2 * R.val)⁻¹)⁻¹ := by
  rw [join_eq, ← two_val]
  rfl

theorem cert_true_val (R X d : PosRat) : Cert R true X d ↔ R.val / d.val ≤ X.val :=
  cert_true_iff R X d

theorem cert_false_val (R X d : PosRat) : Cert R false X d ↔ X.val ≤ d.val / R.val :=
  cert_false_iff R X d

/-- Pointwise readout: an observation within a multiplicative factor `B`
of an exact wire is sufficient whenever `B * d` is strictly below scale. -/
theorem separate {R B X d W : PosRat} {b : Bool} (h : Cert R b X d)
    (hg : (B * d).val < R.val) (hn : X ≤ B * W ∧ W ≤ B * X) : decide (1 < W.val) = b := by
  have hnot : ¬ R ≤ B * d := Rat.not_le.mpr hg
  cases b with
  | false =>
    apply decide_eq_false
    intro k
    have t : one ≤ W := Rat.le_of_lt k
    have s := mul_mono R (le_trans t hn.2)
    rw [mul_one, ← mul_assoc, mul_comm R B, mul_assoc] at s
    exact hnot (le_trans s (mul_mono B h))
  | true =>
    apply decide_eq_true
    apply Rat.not_le.mp
    intro k
    have t : W ≤ one := k
    have s := mul_mono d (le_trans ((cert_true_iff R X d).mp h) (le_trans hn.1 (mul_mono B t)))
    rw [mul_one, mul_comm R (inv d), mul_inv_cancel, mul_comm d B] at s
    exact hnot s

#print axioms positive
#print axioms scale
#print axioms meet_val
#print axioms join_val
#print axioms cert_true_val
#print axioms cert_false_val
#print axioms separate

end PosRat

end CCV.Lift.Scalar
