import CCV.Slots.Core
import CCV.Ball.Freeze

namespace CCV.Slots

open CCV.Ball CCV.Spin

variable {L n : Nat} {V : Type} [Space V] (R : Rep n V)
    {C F : Nat → Mat n} {s : Mat n}

private theorem sum_eq {f g : Nat → Rat} {m : Nat} (h : ∀ j, j < m → f j = g j) :
    total m f = total m g := by
  induction m with
  | zero => rfl
  | succ m ih => rw [total, total, ih (fun j hj => h j (by omega)), h m (by omega)]

theorem lift_trunc (h : ∀ i, i ≤ L → C i = F i) (s : Mat n) :
    Box.lift (L := L) R C s = Box.lift R F s := by
  funext u
  apply Box.ext_project R
  · intro k hk
    rw [Box.read_lift R C s hk, Box.read_lift R F s hk, Box.conv, Box.conv]
    apply R.ext; intro t
    rw [Box.ip_vsum, Box.ip_vsum]
    apply sum_eq; intro j _
    rw [Box.term, Box.term, h (k-j) (by omega)]
  · rw [Box.project_lift, Box.project_lift]

theorem project_diag (E : Mat n) (u : Box L V) :
    Box.project (Box.diag (R.op E) u) = R.op E (Box.project u) := by
  apply R.ext; intro t
  rw [Box.project_ip, R.op_sa, Box.project_ip]
  simp only [Box.read_diag, Box.extra_diag, R.op_sa E t]

include R in
theorem project_sum (u v : Box L V) :
    Box.project (addV u v) = addV (Box.project u) (Box.project v) := by
  apply R.ext; intro t
  have h (m : Nat) : ordinaryProj m (fun k => ip t (Box.read k (Box.zip addV u v))) =
      ordinaryProj m (fun k => ip t (Box.read k u)) +
      ordinaryProj m (fun k => ip t (Box.read k v)) := by
    induction m with
    | zero => simp only [ordinaryProj, Rat.zero_add]
    | succ m ih =>
      simp only [ordinaryProj, ih]
      rw [Box.read_zip, ip_add_right]; grind
  change ip t (Box.project (Box.zip addV u v)) = _
  rw [Box.project_ip, ip_add_right, Box.project_ip, Box.project_ip, h, Box.extra_zip,
    ip_add_right]
  grind

theorem lift_constant (L : Nat) (E : Mat n) :
    Box.lift (L := L) R (constCoeff E) E = Box.diag (R.op E) := by
  funext u
  apply Box.ext_project R
  · intro k hk
    rw [Box.read_lift R _ _ hk, Box.read_diag, Box.conv]
    apply R.ext; intro t
    rw [Box.ip_vsum, Box.total_point _ k _ (by
      intro j hj hjk
      rw [Box.term, constCoeff, ite_eq_right (by omega), R.op_scalar,
        ip_smul_right, ip_smul_right, Rat.zero_mul, Rat.mul_zero]),
      ite_eq_left (Nat.lt_succ_self _), Box.term, Nat.sub_self, Rat.pow_zero,
      constCoeff, ite_eq_left rfl, ip_smul_right, Rat.one_mul]
  · rw [Box.project_lift, project_diag]

/-- Only the constant block changes. The projection is essential: a proof on
    ordinary coefficients alone would not fix the last component. -/
theorem lift_defect (E : Mat n) (h0 : F 0 = add (C 0) E)
    (hp : ∀ k, 0 < k → k ≤ L → F k = C k) (s : Mat n) :
    Box.lift (L := L) R F (add s E) =
      fun u => addV (Box.lift R C s u) (Box.diag (R.op E) u) := by
  funext u
  apply Box.ext_project R
  · intro k hk
    have h : Box.vsum (Box.term R F u k) k = Box.vsum (Box.term R C u k) k := by
      apply R.ext; intro t
      rw [Box.ip_vsum, Box.ip_vsum]
      apply sum_eq; intro j hj
      rw [Box.term, Box.term, hp (k-j) (by omega) (by omega)]
    change _ = Box.read k (Box.zip addV _ _)
    rw [Box.read_zip, Box.read_diag, Box.read_lift R _ _ hk, Box.read_lift R _ _ hk,
      Box.conv_split, Box.conv_split, h, h0, R.op_add]
    apply R.ext; intro t
    simp only [ip_add_right, Rat.add_assoc]
  · rw [Box.project_lift, project_sum R, Box.project_lift, project_diag, R.op_add]

theorem rebase (y x : Mat n) : add x (sub y x) = y := by
  apply Mat.ext
  · simp only [add, sub]; grind
  · intro i; simp only [add, sub, Four.plus]; grind

/-- The error is computed from the raw row at the old parents, before replacing
    the center. No property of the desired endpoint is assumed. -/
theorem freeze_series {j : Nat} {D e : Rat} {A : Mat n}
    (h : Chain .series D e j (Box.diag (L := L) (R.op A)) (Box.lift R C s))
    (hl : Lower (1/D) (R.op A)) (he : Near e (R.op (F 0)) (R.op (C 0)))
    (hp : ∀ k, 0 < k → k ≤ L → F k = C k) :
    Chain .series D e (j+1) (Box.diag (L := L) (R.op A))
      (Box.lift R F (add s (sub (F 0) (C 0)))) := by
  rw [lift_defect R _ (rebase (F 0) (C 0)).symm hp]
  have hd : R.op (sub (F 0) (C 0)) = diff (R.op (F 0)) (R.op (C 0)) :=
    funext (R.op_sub _ _)
  rw [hd]
  exact (Box.layout L V).freeze h (Box.diagonal _) hl (Box.diagonal _)
    (R.op_sa _) (R.op_sa _) he

#print axioms lift_trunc
#print axioms lift_constant
#print axioms lift_defect
#print axioms freeze_series

end CCV.Slots
