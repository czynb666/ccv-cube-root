import CCV.Ratio.Base

namespace CCV.Ratio

private theorem weight_cancel (B : Nat) : (1/4 : Rat)^B * (4 : Rat)^B = 1 := by
  induction B with
  | zero => rw [Rat.pow_zero, Rat.pow_zero, Rat.one_mul]
  | succ B ih =>
    rw [Rat.pow_succ, Rat.pow_succ, Rat.mul_comm ((1/4 : Rat)^B), Rat.mul_assoc,
      ← Rat.mul_assoc ((1/4 : Rat)^B), ih, Rat.one_mul]
    grind

theorem proj_T (B : Nat) (c : Seq) (s : Rat) (x : Vec) :
    proj B (T B c s x) = s * proj B x := by
  simp only [T, proj, ← Rat.mul_assoc ((1/4 : Rat)^B) ((4 : Rat)^B), weight_cancel,
    Rat.one_mul]
  grind

theorem same_of_proj {B : Nat} {x y : Vec} (h : ∀ k, k ≤ B → x.xs k = y.xs k)
    (hp : proj B x = proj B y) : Same B x y := by
  refine ⟨h, ?_⟩
  have hx : rs (B+1) (fun k => (1/4 : Rat)^k * x.xs k) =
      rs (B+1) (fun k => (1/4 : Rat)^k * y.xs k) := by
    apply rs_congr
    intro k hk
    rw [h k (Nat.le_of_lt_succ hk)]
  unfold proj at hp
  rw [hx] at hp
  have hw : (4 : Rat)^B * (1/4 : Rat)^B = 1 := (Rat.mul_comm _ _).trans (weight_cancel B)
  simpa only [← Rat.mul_assoc, hw, Rat.one_mul] using
    congrArg (fun z => (4 : Rat)^B * z) (Rat.add_left_cancel _ hp)

-- The ordinary sum loses its head and never reads x_B. The star absorbs x_B separately.
private theorem rs_shift (B : Nat) (x : Vec) (f : Nat → Rat → Rat) (hf : f 0 0 = 0) :
    rs (B+1) (fun k => f k ((shift B x).xs k)) =
      rs B (fun k => f (k+1) (x.xs k / 2)) := by
  rw [rs_head]
  simp [shift, hf, Rat.zero_add]

theorem proj_shift (B : Nat) (x : Vec) : proj B (shift B x) = proj B x / 8 := by
  have hs : rs (B+1) (fun k => (1/4 : Rat)^k * (shift B x).xs k) =
      (1/8 : Rat) * rs B (fun k => (1/4 : Rat)^k * x.xs k) := by
    rw [rs_shift B x (fun k u => (1/4 : Rat)^k * u) (Rat.mul_zero _), ← rs_mul]
    apply rs_congr
    intro k _
    rw [Rat.pow_succ]
    grind
  unfold proj
  rw [hs, rs_succ]
  simp only [shift]
  grind

private theorem proj_add (B : Nat) (x y : Vec) :
    proj B (addV x y) = proj B x + proj B y := by
  simp only [proj, addV, Rat.mul_add, rs_add]
  grind

private theorem pos_high (i : Nat) : scaled pos (i+1+1) = 0 := by
  simp [scaled, pos, Rat.mul_zero]

private theorem pos_coord (B : Nat) (x : Vec) (k : Nat) :
    conv (scaled pos) x.xs k = (addV x (shift B x)).xs k := by
  rw [conv, rs_head]
  cases k with
  | zero => simp [scaled, pos, addV, shift, rs_zero, Rat.pow_zero, Rat.one_mul, Rat.add_zero]
  | succ k =>
    rw [rs_head]
    simp only [pos_high, rs_mul]
    simp [scaled, pos, addV, shift, Rat.pow_zero, Rat.pow_succ, Rat.zero_mul, Rat.one_mul,
      Rat.add_zero]
    grind

theorem T_pos (B : Nat) (x : Vec) :
    Same B (T B pos (9/8) x) (addV x (shift B x)) := by
  refine same_of_proj (fun k _ => pos_coord B x k) ?_
  rw [proj_T, proj_add, proj_shift]
  grind

private theorem square_nn (u : Rat) : 0 ≤ u * u := by
  by_cases hu : 0 ≤ u
  · exact Rat.mul_nonneg hu hu
  · have h : 0 ≤ -u := by grind
    have := Rat.mul_nonneg h h
    grind

private theorem tail_bound (u v : Rat) :
    4 * ((u + v) / 8 * ((u + v) / 8)) ≤ u * u + v * v := by
  have := square_nn (u - v)
  have hu := square_nn u
  have hv := square_nn v
  grind

theorem shift_bound (B : Nat) (x : Vec) : 4 * N B (shift B x) ≤ N B x := by
  have hs : 4 * rs (B+1) (fun k => (shift B x).xs k * (shift B x).xs k) =
      rs B (fun k => x.xs k * x.xs k) := by
    rw [rs_shift B x (fun _ u => u * u) (Rat.mul_zero _), ← rs_mul]
    apply rs_congr
    intro k _
    grind
  unfold N
  rw [Rat.mul_add, hs, rs_succ, Rat.add_assoc]
  exact Rat.add_le_add_left.mpr (tail_bound (x.xs B) x.star)

#print axioms proj_T
#print axioms same_of_proj
#print axioms proj_shift
#print axioms T_pos
#print axioms shift_bound

end CCV.Ratio
