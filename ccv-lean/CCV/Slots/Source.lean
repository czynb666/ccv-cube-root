import CCV.Slots.Core
import CCV.Spin.Backsolve

namespace CCV.Slots

open CCV.Ball CCV.Spin

variable {n L : Nat} {V : Type} [Space V] (R : Rep n V) {r D e : Rat}

private theorem shift_zero (u : Box L V) :
    Box.read 0 (Box.shift u) = smulV 0 u.extra := by
  rw [Box.read_eq (Nat.zero_le _)]
  rfl

private theorem shift_succ {k : Nat} (hk : k+1 ≤ L) (u : Box L V) :
    Box.read (k+1) (Box.shift u) = smulV (1/2) (Box.read k u) :=
  Box.shift_spec.2.1 k hk u

private theorem prefix_shift (t : V) (u : Box L V) (m : Nat) (hm : m ≤ L) :
    ordinaryProj (m+1) (fun k => ip t (Box.read k (Box.shift u))) =
      1/8 * ordinaryProj m (fun k => ip t (Box.read k u)) := by
  induction m with
  | zero => simp only [ordinaryProj, shift_zero, ip_smul_right, Rat.zero_mul, Rat.mul_zero,
      Rat.zero_add]
  | succ m ih =>
    rw [ordinaryProj, ih (by omega), shift_succ hm, ip_smul_right, Rat.pow_succ, ordinaryProj]
    grind

include R in
/-- The star term restores the last ordinary slot lost by the finite shift. -/
theorem project_shift (u : Box L V) : Box.project (Box.shift u) = smulV (1/8) (Box.project u) := by
  apply R.ext; intro t
  have hs : (Box.shift u).extra = smulV (1/8) (addV (Box.read L u) u.extra) := rfl
  rw [Box.project_ip, prefix_shift t u L (Nat.le_refl _), ip_smul_right, Box.project_ip,
    ordinaryProj, hs, ip_smul_right, ip_add_right]
  grind

private theorem read_source (r : Rat) (u : Box L V) (k : Nat) :
    Box.read k (scaleOp r (posSource Box.shift) u) =
      smulV r (addV (Box.read k u) (Box.read k (Box.shift u))) := by
  change Box.read k (Box.diag (smulV r) (Box.zip addV u (Box.shift u))) = _
  rw [Box.read_diag, Box.read_zip]

include R in
private theorem project_source (r : Rat) (u : Box L V) :
    Box.project (scaleOp r (posSource Box.shift) u) = smulV (r * (9/8)) (Box.project u) := by
  apply R.ext; intro t
  have h (m : Nat) :
      ordinaryProj m (fun k => ip t (Box.read k (scaleOp r (posSource Box.shift) u))) =
      r * (ordinaryProj m (fun k => ip t (Box.read k u)) +
        ordinaryProj m (fun k => ip t (Box.read k (Box.shift u)))) := by
    induction m with
    | zero => simp only [ordinaryProj, Rat.zero_add, Rat.mul_zero]
    | succ m ih =>
      rw [ordinaryProj, ih, read_source, ip_smul_right, ip_add_right, ordinaryProj, ordinaryProj]
      grind
  have hs : (scaleOp r (posSource Box.shift) u).extra =
      smulV r (addV u.extra (Box.shift u).extra) := rfl
  have he := congrArg (ip t) (project_shift R u)
  rw [ip_smul_right, Box.project_ip, Box.project_ip] at he
  rw [Box.project_ip, h, hs, ip_smul_right, ip_add_right, ip_smul_right, Box.project_ip]
  grind

private theorem conv_pos (r : Rat) (u : Box L V) {k : Nat} (hk : k ≤ L) :
    Box.conv R (posCoeff r) u k = smulV r (addV (Box.read k u) (Box.read k (Box.shift u))) := by
  apply R.ext; intro t
  rw [Box.conv_split, ip_add_right, Box.ip_vsum, posCoeff, ite_eq_left (Nat.zero_le _),
    R.op_scalar, ip_smul_right, ip_smul_right, ip_add_right]
  cases k with
  | zero => rw [total, shift_zero, ip_smul_right, Rat.zero_mul, Rat.add_zero, Rat.zero_add]
  | succ k =>
    rw [Box.total_point _ k _ (by
      intro i hi hne
      rw [Box.term, posCoeff, ite_eq_right (by omega), R.op_scalar, ip_smul_right,
        ip_smul_right, Rat.zero_mul, Rat.mul_zero]), ite_eq_left (Nat.lt_succ_self k),
      Box.term, show k+1-k = 1 by omega, posCoeff, ite_eq_left (Nat.le_refl 1),
      R.op_scalar, shift_succ hk, ip_smul_right, ip_smul_right, ip_smul_right,
      show (1/2 : Rat)^1 = 1/2 by decide +kernel]
    grind

theorem diag_scalar (r : Rat) :
    Box.diag (L := L) (R.op (scalar r)) = scaleOp r id := by
  rw [show R.op (scalar r) = smulV r from funext (R.op_scalar r)]
  rfl

theorem lift_pos (r : Rat) :
    Box.lift (L := L) R (posCoeff r) (scalar (r * (9/8))) = scaleOp r (posSource Box.shift) := by
  funext u
  apply Box.ext_project R
  · intro k hk
    rw [Box.read_lift R _ _ hk, conv_pos R r u hk, read_source]
  · rw [Box.project_lift, R.op_scalar, project_source R]

private theorem total_scaled {m : Nat} {f g : Nat → Rat} {a : Rat}
    (h : ∀ i, i < m → f i = a * g i) : total m f = a * total m g := by
  induction m with
  | zero => rw [total, total, Rat.mul_zero]
  | succ m ih =>
    rw [total, total, ih (fun i hi => h i (by omega)), h m (by omega), Rat.mul_add]

/-- The strict lower part of row k+1 is -1/2 times all of row k. -/
private theorem neg_prefix (r : Rat) (u : Box L V) (k : Nat) :
    Box.vsum (Box.term R (negCoeff r) u (k+1)) (k+1) =
      smulV (-1/2) (Box.conv R (negCoeff r) u k) := by
  apply R.ext; intro t
  rw [Box.ip_vsum, ip_smul_right, Box.conv, Box.ip_vsum]
  apply total_scaled
  intro i hi
  simp only [Box.term, negCoeff, R.op_scalar, ip_smul_right,
    show k+1-i = k-i+1 by omega, Rat.pow_succ]
  grind

private theorem conv_neg (r : Rat) (s : Mat n) (u : Box L V) {k : Nat} (hk : k ≤ L) :
    addV (Box.conv R (negCoeff r) u k) (Box.read k (Box.shift (Box.lift R (negCoeff r) s u))) =
      smulV r⁻¹ (Box.read k u) := by
  rw [Box.conv_split, negCoeff, Rat.pow_zero, Rat.mul_one, R.op_scalar]
  apply R.ext; intro t
  rw [ip_add_right, ip_add_right]
  cases k with
  | zero =>
    rw [Box.vsum, shift_zero, ip_smul_right, ip_smul_right 0, Rat.zero_mul, Rat.zero_mul,
      Rat.zero_add, Rat.add_zero]
  | succ k =>
    rw [neg_prefix, shift_succ hk, Box.read_lift R _ _ (show k ≤ L by omega),
      ip_smul_right, ip_smul_right (1/2)]
    grind

private theorem scalar_pair (hr : 0 < r) : InvPair (R.op (scalar r)) (R.op (scalar r⁻¹)) := by
  have := Rat.mul_inv_cancel _ (Rat.ne_of_gt hr)
  constructor <;> intro u <;> apply R.ext <;> intro t <;>
    simp only [R.op_scalar, ip_smul_right] <;> grind

private theorem endpoint_pos (hr : 0 < r) : 0 < r * (9/8) :=
  Rat.mul_pos hr (by decide +kernel)

private theorem pos_neg_cancel (hr : 0 < r) (u : Box L V) :
    Box.lift R (posCoeff r) (scalar (r * (9/8)))
      (Box.lift R (negCoeff r) (scalar (r * (9/8))⁻¹) u) = u := by
  apply Box.ext_project R
  · intro k hk
    rw [lift_pos, read_source, Box.read_lift R _ _ hk, conv_neg R r _ u hk]
    simpa only [R.op_scalar] using (scalar_pair R hr).1 (Box.read k u)
  · rw [Box.project_lift, Box.project_lift, (scalar_pair R (endpoint_pos hr)).1]

private theorem pos_inverse (hr : 0 < r) :
    InvPair (Box.lift (L := L) R (posCoeff r) (scalar (r * (9/8))))
      (Box.backsolve R (posCoeff r) (scalar (r * (9/8)))) := by
  have hd {x : Rat} (hx : 0 < x) : det (scalar (n := n) x) ≠ 0 := by
    apply Rat.ne_of_gt
    apply R.det_pos
    intro v hv; rw [R.q_scalar]; exact Rat.mul_pos hx hv
  exact Box.lift_inv R _ _ L (hd hr) (hd (endpoint_pos hr))

/-- The alternating coefficients and the reciprocal endpoint solve the same
    triangular system, on all inputs, as the finite substitution algorithm. -/
theorem lift_neg (hr : 0 < r) :
    Box.lift (L := L) R (negCoeff r) (scalar (r * (9/8))⁻¹) =
      Box.backsolve R (posCoeff r) (scalar (r * (9/8))) := by
  funext u
  exact ((pos_inverse R hr).2 _).symm.trans
    (congrArg (Box.backsolve R (posCoeff r) (scalar (r * (9/8)))) (pos_neg_cancel R hr u))

theorem source_inv (hr : 0 < r) :
    InvPair (Box.lift (L := L) R (posCoeff r) (scalar (r * (9/8))))
      (Box.lift R (negCoeff r) (scalar (r * (9/8))⁻¹)) := by
  rw [lift_neg R hr]
  exact pos_inverse R hr

theorem shift_inv (hr : 0 < r) :
    InvPair (scaleOp r (posSource Box.shift))
      (Box.lift (L := L) R (negCoeff r) (scalar (r * (9/8))⁻¹)) := by
  rw [← lift_pos R]
  exact source_inv R hr

theorem lift_neg_shift (hr : 0 < r) (u : Box L V) :
    posSource Box.shift (Box.lift R (negCoeff r) (scalar (r * (9/8))⁻¹) u) = smulV r⁻¹ u := by
  have h := Box.diag_inv (L := L) (scalar_pair R hr)
  rw [diag_scalar, diag_scalar] at h
  exact (h.2 _).symm.trans (congrArg (scaleOp r⁻¹ id) ((shift_inv R hr).1 u))

theorem positive (hr : 0 < r) :
    Chain .series D e 0 (Box.diag (L := L) (R.op (scalar r)))
      (Box.lift R (posCoeff r) (scalar (r * (9/8)))) := by
  rw [diag_scalar, lift_pos]
  exact (Box.layout L V).positive_source Box.shift_spec hr

theorem negative (hr : 0 < r) :
    Chain .series D e 0 (Box.diag (L := L) (R.op (scalar r⁻¹)))
      (Box.lift R (negCoeff r) (scalar (r * (9/8))⁻¹)) := by
  apply (Box.layout L V).negative_source Box.shift_spec hr _ (shift_inv R hr)
  rw [← diag_scalar R]
  exact Box.diag_inv (scalar_pair R hr)

#print axioms project_shift
#print axioms diag_scalar
#print axioms lift_pos
#print axioms lift_neg
#print axioms source_inv
#print axioms shift_inv
#print axioms lift_neg_shift
#print axioms positive
#print axioms negative

end CCV.Slots
