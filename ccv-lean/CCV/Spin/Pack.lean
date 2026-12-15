import CCV.Spin.Symmetry

namespace CCV.Spin.Mixed

open CCV.Ball CCV.Model CCV.Lift.Mixed

variable {n : Nat} {V : Type} [Space V] (R : Rep n V) {r x y a b : Rat} {i j : Fin n}

theorem scalar_le : R.LE (scalar a) (scalar b) ↔ a ≤ b := by
  refine ⟨fun h => ?_, (scalar_map R).mono⟩
  have k := h R.f
  rw [R.q_f, R.q_f] at k; exact k

theorem bit_bound (p : Bool) : (ops R).bitBound (scalar r) p (scalar a) (scalar x) ↔
    (if p then a⁻¹ else a) ≤ r⁻¹ * x := by
  change R.LE (if p then inv (scalar a) else scalar a)
    (scl (inv (scalar (n := n) r)).a (scalar x)) ↔ _
  rw [inv_scalar, inv_scalar, scl_scalar]
  cases p <;> exact scalar_le R

include R in
theorem reciprocal_mono (ha : 0 < a) (hb : 0 < b) (h : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have e := R.inv_antitone (R.scalar_pd ha) (R.scalar_pd hb) ((scalar_le R).mpr h)
  rw [inv_scalar, inv_scalar] at e; exact (scalar_le R).mp e

include R in
theorem true_lower (hr : 0 < r) (ha : 0 < a) (hx : 0 < x) (h : a⁻¹ ≤ r⁻¹ * x) :
    r * x⁻¹ ≤ a := by
  have he := reciprocal_mono R (Rat.inv_pos.mpr ha) (Rat.mul_pos (Rat.inv_pos.mpr hr) hx) h
  rwa [Rat.inv_mul_rev, Rat.inv_inv, Rat.inv_inv, Rat.mul_comm] at he

theorem proj_mono {S : Mat n} (hs : jordan S S = S) (h : x ≤ y) : R.LE (scl x S) (scl y S) := by
  intro u; rw [R.q_scl, R.q_scl]
  exact Rat.mul_le_mul_of_nonneg_right h (projector_psd R hs u)

theorem proj_pos_scale {S : Mat n} (hs : jordan S S = S) (h : 0 < x) :
    R.LE (scalar 0) (scl x S) := R.zero_le_iff.mpr (R.support_projector hs h).psd

private theorem pack_one (hn : 2 ≤ n) (hr : 0 < r) (hij : i ≠ j)
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (h1 : a⁻¹ ≤ r⁻¹ * x) (h2 : b ≤ r⁻¹ * y) :
    let H := add (scl a (P i)) (scl b (P j))
    R.LE (compress (P i) (inv H)) (scl r⁻¹ (scl x (P i))) ∧
    R.LE (compress (Q i) H) (scl (r⁻¹ * Four.sigma n) (scl y (Q i))) := by
  constructor
  · apply (R.uncompress_support hn (R.pack_pd hn hij ha hb) (Rat.inv_pos.mpr hr)
      (R.support_projector (P_sq hn i) hx)).mpr
    rw [Rat.inv_inv, pinv_atom _ (det_P hn i) rfl, scl_scl]
    have hh := R.add_mono (proj_mono R (P_sq hn i) (true_lower R hr ha hx h1))
      (proj_pos_scale R (P_sq hn j) hb)
    rw [add_zero] at hh; exact hh
  · rw [compress_Q hn, ellQ_add, ellQ_scl, ellQ_scl, ellQ_P hn, ellQ_P_ne hn hij, scl_scl]
    apply proj_mono R (Q_sq hn i)
    have := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt (Four.sigma_pos hn)); grind

theorem pack_dirs (hn : 2 ≤ n) (hr : 0 < r) (hij : i ≠ j) (p q : Bool)
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (h1 : (if p then a⁻¹ else a) ≤ r⁻¹*x) (h2 : (if q then b⁻¹ else b) ≤ r⁻¹*y) :
    (ops R).directions (scalar r) (.plane (Plane.pack i j p q))
      (add (scl a (P i)) (scl b (P j))) (plane (Four.Wire.pack i j p q x y)) := by
  rw [directions_iff R hn]
  cases p <;> cases q <;>
    simp only [Plane.pack, Plane.join, hij, Bool.false_eq_true,
      ite_true, ite_false, Cone.proj, plane, Cone.wireC, Cone.wireD, Four.Wire.pack,
      Cone.value, Cone.dualValue, compl_zero, compl_one, compl_P, compress_zero, compress_one] at *
  · constructor
    · rw [scl_scalar, Rat.mul_zero]; exact R.le_refl _
    · rw [D_packed, scl_scl, Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt (Four.sigma_pos hn)),
        Rat.mul_one, scl_add, scl_scl, scl_scl]
      exact R.add_mono (proj_mono R (P_sq hn i) h1) (proj_mono R (P_sq hn j) h2)
  · have h := pack_one R hn hr (Ne.symm hij) hb ha hy h2 h1
    have eq : add (scl a (P i)) (scl b (P j)) = add (scl b (P j)) (scl a (P i)) :=
      Mat.ext (Rat.add_comm ..) (fun _ => Rat.add_comm ..)
    rw [eq]; exact h
  · exact pack_one R hn hr hij ha hb hx h1 h2
  · constructor
    · rw [← inv_pack_P hn hij hx hy, ← inv_scl hr]
      have hm := R.add_mono (proj_mono R (P_sq hn i) (true_lower R hr ha hx h1))
        (proj_mono R (P_sq hn j) (true_lower R hr hb hy h2))
      rw [← scl_scl, ← scl_scl, ← scl_add] at hm
      exact R.inv_antitone (R.scl_pd hr (R.pack_pd hn hij (Rat.inv_pos.mpr hx) (Rat.inv_pos.mpr hy)))
        (R.pack_pd hn hij ha hb) hm
    · rw [scl_scalar, Rat.mul_zero]; exact R.le_refl _

theorem pack (hn : 2 ≤ n) (hr : 0 < r) {p q : Bool} {X Y : Mat n} {c d : Ticket n (Mat n)}
    (hij : i ≠ j) (ha : (ops R).positive X) (hb : (ops R).positive Y)
    (hx : (ops R).positive (Ops.loss p c)) (hy : (ops R).positive (Ops.loss q d))
    (h1 : (ops R).bitBound (scalar r) p X (Ops.loss p c))
    (h2 : (ops R).bitBound (scalar r) q Y (Ops.loss q d)) :
    (ops R).PD ((ops R).pack i j X Y) ∧ (ops R).directions (scalar r) (.plane (Plane.pack i j p q))
      ((ops R).pack i j X Y) ((ops R).packed i j p q c d) := by
  obtain ⟨a,pa,rfl⟩ := (positive_iff R).mp ha
  obtain ⟨b,pb,rfl⟩ := (positive_iff R).mp hb
  obtain ⟨x,px,ex⟩ := (positive_iff R).mp hx
  obtain ⟨y,py,ey⟩ := (positive_iff R).mp hy
  rw [ex, bit_bound R] at h1
  rw [ey, bit_bound R] at h2
  have e : (ops R).packed i j p q c d = plane (Four.Wire.pack i j p q x y) := by
    rw [← packed R hn hij, Ops.packed.eq_def, ex, ey, Ops.packed.eq_def, loss_bit, loss_bit]
  rw [e]
  exact ⟨(pd_iff R hn).mpr (R.pack_pd hn hij pa pb), pack_dirs R hn hr hij p q pa pb px py h1 h2⟩

#print axioms pack_dirs
#print axioms pack

end CCV.Spin.Mixed
