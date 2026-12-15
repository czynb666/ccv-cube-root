import CCV.Spin.Pack

namespace CCV.Spin.Mixed

open CCV.Ball CCV.Model CCV.Lift.Mixed

variable {n : Nat} {V : Type} [Space V] (R : Rep n V) {r : Rat} {A B : Mat n}
    {u : Four.Wire n} {i : Fin n}

theorem ellP_mono (hn : 2 ≤ n) (i : Fin n) (h : R.LE A B) : ellP i A ≤ ellP i B := by
  rw [R.ellP_test hn, R.ellP_test hn]
  exact Rat.mul_le_mul_of_nonneg_left (h _) (by decide)

theorem ellQ_mono (hn : 2 ≤ n) (i : Fin n) (h : R.LE A B) : ellQ i A ≤ ellQ i B := by
  rw [R.ellQ_test hn, R.ellQ_test hn]
  exact Rat.mul_le_mul_of_nonneg_left (h _) (by decide)

theorem ellP_pos (hn : 2 ≤ n) (i : Fin n) (h : R.PD A) : 0 < ellP i A := by
  have e := R.ellP_test hn i (scalar 1)
  rw [ellP_scalar, R.q_scalar] at e
  rw [R.ellP_test hn]; exact Rat.mul_pos (by decide) (h _ (by grind))

theorem ellQ_pos (hn : 2 ≤ n) (i : Fin n) (h : R.PD A) : 0 < ellQ i A := by
  have e := R.ellQ_test hn i (scalar 1)
  rw [ellQ_scalar, R.q_scalar] at e
  rw [R.ellQ_test hn]; exact Rat.mul_pos (by decide) (h _ (by grind))

theorem lower_read (hn : 2 ≤ n) (hr : 0 < r) (hu : u.Valid) (ha : R.PD A)
    (h : (ops R).directions (scalar r) (.plane u.tag) A (plane u)) (i : Fin n) :
    r * ellQ i (pinv (Cone.wireC u)) ≤ ellQ i A ∧
    (Four.sigma n)⁻¹ * r * ellP i (pinv (Cone.wireD u)) ≤ ellP i (inv A) := by
  obtain ⟨p,q⟩ := (directions_iff R hn).mp h
  obtain ⟨hp,hq,_⟩ := plane_support R hn hu
  change R.Supported ((ops R).proj (.plane u.tag)) (Cone.wireC u) at hp
  change R.Supported (sub (scalar 1) ((ops R).proj (.plane u.tag))) (Cone.wireD u) at hq
  rw [plane_proj] at hp hq
  dsimp only [plane] at p q
  rw [R.uncompress_support hn ha (Rat.inv_pos.mpr hr) hp, Rat.inv_inv] at p
  rw [← inv_inv (Rat.ne_of_gt (R.det_pos ha)), R.uncompress_support hn (R.inv_pd ha)
      (Rat.mul_pos (Rat.inv_pos.mpr hr) (Four.sigma_pos hn)) hq,
    Rat.inv_mul_rev, Rat.inv_inv] at q
  have a := ellQ_mono R hn i p
  have b := ellP_mono R hn i q
  rw [ellQ_scl] at a; rw [ellP_scl] at b
  exact ⟨a, b⟩

private theorem cancel_sigma (hn : 2 ≤ n) {a y : Rat}
    (h : a ≤ r⁻¹ * Four.sigma n * y) : (Four.sigma n)⁻¹ * a ≤ r⁻¹ * y := by
  have he := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt (Rat.inv_pos.mpr (Four.sigma_pos hn)))
  have := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Four.sigma_pos hn)); grind

/-- The lower bounds use the opposite compression of the support inverse.
    The upper bounds test the original two compressed inequalities. -/
theorem split_bounds (hn : 2 ≤ n) (hr : 0 < r) (hu : u.Valid) (ha : R.PD A)
    (h : (ops R).directions (scalar r) (.plane u.tag) A (plane u)) (i : Fin n) :
    let x := r⁻¹ * (u.splitLosses i).1
    let y := r⁻¹ * (u.splitLosses i).2
    let p := ellP i (inv A)
    let q := (Four.sigma n)⁻¹ * ellQ i A
    (if (Plane.split i u.tag).1 then p ≤ x else x⁻¹ ≤ p) ∧
    (if (Plane.split i u.tag).2 then y⁻¹ ≤ q else q ≤ y) := by
  obtain ⟨lp,lq⟩ := lower_read R hn hr hu ha h i
  obtain ⟨p,q⟩ := (directions_iff R hn).mp h
  have ep := ellP_mono R hn i p
  have eq := ellQ_mono R hn i q
  have hs := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Four.sigma_pos hn))
  rcases wire_cases hu with ⟨w,hw,rfl⟩ | ⟨j,x,y,hx,hy,rfl⟩ | ⟨w,hw,rfl⟩
  · change _ * ellP i (pinv (D w)) ≤ _ at lq
    rw [pinv_inv (Rat.ne_of_gt (det_D_pos hn hw)), ellP_inv_D hn] at lq
    change ellQ i (compress (sub (scalar 1) (scalar 0)) A) ≤ ellQ i (scl _ (D w)) at eq
    rw [compl_zero, compress_one, ellQ_scl, ellQ_D hn] at eq
    change (r⁻¹ * (Four.delta w / Four.r w i))⁻¹ ≤ ellP i (inv A) ∧
        (Four.sigma n)⁻¹ * ellQ i A ≤ r⁻¹ * Four.r w i
    refine ⟨?_, cancel_sigma hn eq⟩
    simp only [Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv] at lq ⊢; grind
  · change r * ellQ i (pinv (scl x (P j))) ≤ _ at lp
    change _ * ellP i (pinv (scl y (Q j))) ≤ _ at lq
    change ellP i (compress (P j) (inv A)) ≤ ellP i (scl _ (scl x (P j))) at ep
    change ellQ i (compress (sub (scalar 1) (P j)) A) ≤ ellQ i (scl _ (scl y (Q j))) at eq
    by_cases e : i = j
    · subst j
      rw [compress_P hn, ellP_scl, ellP_scl, ellP_scl, ellP_P hn, Rat.mul_one, Rat.mul_one] at ep
      rw [compl_P, compress_Q hn, ellQ_scl, ellQ_scl, ellQ_scl, ellQ_Q hn, Rat.mul_one,
        Rat.mul_one] at eq
      simp only [Four.Wire.splitLosses, Four.Wire.tag, Four.Dir.tag, Plane.split, ite_true,
        Bool.false_eq_true, ite_false]
      exact ⟨ep, cancel_sigma hn eq⟩
    · rw [pinv_atom _ (det_P hn j) rfl, ellQ_scl, ellQ_P_ne hn e] at lp
      rw [pinv_atom _ (det_Q hn j) rfl, ellP_scl, ellP_Q_ne hn e] at lq
      have el := Rat.mul_le_mul_of_nonneg_left lp (Rat.le_of_lt (Rat.inv_pos.mpr (Four.sigma_pos hn)))
      simp only [Four.Wire.splitLosses, Four.Wire.tag, Four.Dir.tag, Plane.split, ite_eq_right e,
        Bool.false_eq_true, ite_false, ite_true, Rat.inv_mul_rev, Rat.inv_inv]
      constructor <;> grind
  · change r * ellQ i (pinv (C w)) ≤ _ at lp
    rw [pinv_inv (Rat.ne_of_gt (det_C_pos hn hw)), ellQ_inv_C hn] at lp
    have el := Rat.mul_le_mul_of_nonneg_left lp (Rat.le_of_lt (Rat.inv_pos.mpr (Four.sigma_pos hn)))
    change ellP i (compress (scalar 1) (inv A)) ≤ ellP i (scl _ (C w)) at ep
    rw [compress_one, ellP_scl, ellP_C hn] at ep
    change ellP i (inv A) ≤ r⁻¹ * Four.r w i ∧
      (r⁻¹ * (Four.delta w / Four.r w i))⁻¹ ≤ (Four.sigma n)⁻¹ * ellQ i A
    refine ⟨ep, ?_⟩
    simp only [Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv] at el ⊢; grind

include R in
private theorem recip_bound {a b : Rat} (ha : 0 < a) (hb : 0 < b)
    (h : b⁻¹ ≤ a) : a⁻¹ ≤ b := by
  have e := reciprocal_mono R (Rat.inv_pos.mpr hb) ha h
  rwa [Rat.inv_inv] at e

theorem split_gate (hn : 2 ≤ n) (hr : 0 < r) (i : Fin n) {s : Plane n} {c : Ticket n (Mat n)}
    (ht : c.tag = .plane s) (hc : Formed (ops R) c) (ha : (ops R).PD A)
    (h : (ops R).directions (scalar r) (.plane s) A c) :
    let O := ops R
    let y := O.inv (O.ellP i (O.inv A))
    let z := O.scale (O.inv O.sigma) (O.ellQ i A)
    O.positive y ∧ O.positive z ∧
    O.bitBound (scalar r) (Plane.split i s).1 y (O.splitLosses i s c).1 ∧
    O.bitBound (scalar r) (Plane.split i s).2 z (O.splitLosses i s c).2 := by
  obtain ⟨w,hw,rfl,rfl⟩ := recover_plane R hn ht hc
  have hd := (pd_iff R hn).mp ha
  have hp := ellP_pos R hn i (R.inv_pd hd)
  have hq := Rat.mul_pos (Rat.inv_pos.mpr (Four.sigma_pos hn)) (ellQ_pos R hn i hd)
  have hx := Rat.mul_pos (Rat.inv_pos.mpr hr) ((Four.Wire.split_spec hw i).output_pos
    (w.splitLosses i).1 (.head _))
  have hy := Rat.mul_pos (Rat.inv_pos.mpr hr) ((Four.Wire.split_spec hw i).output_pos
    (w.splitLosses i).2 (by simp))
  obtain ⟨lo,hi⟩ := split_bounds R hn hr hw hd h i
  have ey : (ops R).inv ((ops R).ellP i ((ops R).inv A)) = scalar (ellP i (inv A))⁻¹ :=
    inv_scalar _
  have ez : (ops R).scale ((ops R).inv (ops R).sigma) ((ops R).ellQ i A) =
      scalar ((Four.sigma n)⁻¹ * ellQ i A) := by
    rw [sigma_eq R hn, show (ops R).inv (scalar (Four.sigma n)) = scalar (Four.sigma n)⁻¹ from
      inv_scalar _]
    exact scl_scalar ..
  dsimp only
  rw [ey, ez, plane, split_pair R hn, Cone.split_losses hn hw]
  refine ⟨pos_scalar R (Rat.inv_pos.mpr hp), pos_scalar R hq, ?_, ?_⟩
  · rw [bit_bound R, Rat.inv_inv]
    split <;> rename_i e
    · rwa [ite_eq_left e] at lo
    · rw [ite_eq_right e] at lo; exact recip_bound R hp hx lo
  · rw [bit_bound R]
    split <;> rename_i e
    · rw [ite_eq_left e] at hi; exact recip_bound R hq hy hi
    · rwa [ite_eq_right e] at hi

#print axioms lower_read
#print axioms split_bounds
#print axioms split_gate

end CCV.Spin.Mixed
