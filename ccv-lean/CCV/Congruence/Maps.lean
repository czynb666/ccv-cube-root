import CCV.Congruence.Core

namespace CCV.Congruence

open CCV.Ball CCV.Spin CCV.Lift.Mixed

variable {n : Nat}

private theorem sum_hat (A : Mat n) : add A (hat A) = scalar (2 * A.a) := by
  apply Mat.ext
  · change A.a + A.a = 2 * A.a; grind
  · intro i; change A.z i + -A.z i = 0; grind

theorem kraus_scalar_part (hn : 2 ≤ n) :
    Kraus (concrete hn) (fun A => scalar A.a) := by
  have he (A : Mat n) : scl (1/2) (add A (hat A)) = scalar A.a := by
    rw [sum_hat, scl_scalar, ← Rat.mul_assoc, Rat.div_mul_cancel (by decide), Rat.one_mul]
  simpa only [he] using (Kraus.plus .ident (kraus_hat hn)).scale (t := 1/2) (by decide +kernel)

theorem kraus_ellP (hn : 2 ≤ n) (i : Fin n) :
    Kraus (concrete hn) (fun A => scalar (ellP i A)) := by
  have he (A : Mat n) : add (compress (P i) A) (hat (compress (P i) A)) =
      scalar (ellP i A) := by
    rw [sum_hat, compress_P hn]
    congr 1
    change 2 * (ellP i A * (1/2)) = ellP i A
    grind
  simpa only [he] using (Kraus.plus .ident (kraus_hat hn)).comp (.sandwich (P i))

theorem kraus_ellQ (hn : 2 ≤ n) (i : Fin n) :
    Kraus (concrete hn) (fun A => scalar (ellQ i A)) := by
  simpa only [ellP_hat] using (kraus_ellP hn i).comp (kraus_hat hn)

private theorem kraus_scl_projector (hn : 2 ≤ n) {S : Mat n}
    (hs : compress S (scalar 1) = S) : Kraus (concrete hn) (fun A => scl A.a S) := by
  have he (t : Rat) : compress S (scalar t) = scl t S := by
    simpa only [scl_scalar, Rat.mul_one, hs] using compress_scl t S (scalar 1)
  simpa only [he] using (Kraus.sandwich S).comp (kraus_scalar_part hn)

/-- The spin quadratic identity gives rational weights, including for singular B. -/
private theorem compress_scalar_sum (B : Mat n) (t : Rat) :
    add (compress B (scalar t)) (scl (det B) (scalar t)) = scl (2 * B.a * t) B := by
  rw [compress_eq, hat_scalar]
  apply Mat.ext
  · simp only [add, sub, scl, scalar, dot_zero_right]; grind
  · intro i; simp only [add, sub, scl, scalar, dot_zero_right, Four.plus, Four.scale]; grind

/-- The scalar parent may be an arbitrary matrix coefficient. Only the fixed
    multiplier B is required to be positive semidefinite. -/
theorem kraus_scl_psd (hn : 2 ≤ n) {B : Mat n} (hb : PSD ((concrete hn).op B)) :
    Kraus (concrete hn) (fun A => scl A.a B) := by
  let R := concrete hn
  obtain ⟨ha, hd⟩ := R.psd_iff.mp hb
  by_cases hz : B.a = 0
  · have h := R.q_norm_identity B R.f
    rw [R.unit, hz] at h
    have := N_nonneg (R.op B R.f)
    rw [singular_zero hn (by grind : det B = 0) hz]
    exact kraus_scl_projector hn (compress_zero _)
  have hp : 0 < 2 * B.a := by grind
  have he (t : Rat) : scl (2 * B.a)⁻¹
      (add (compress B (scalar t)) (scl (det B) (scalar t))) = scl t B := by
    rw [compress_scalar_sum, scl_scl, ← Rat.mul_assoc, Rat.mul_comm (2 * B.a)⁻¹,
      Rat.mul_inv_cancel _ (Rat.ne_of_gt hp), Rat.one_mul]
  have k := (Kraus.sandwich (R := R) B).plus (.scale .ident hd)
  simpa only [he] using (k.scale (Rat.le_of_lt (Rat.inv_pos.mpr hp))).comp (kraus_scalar_part hn)

theorem kraus_lc (hn : 2 ≤ n) (f : Form n) :
    Kraus (concrete hn) (fun A => scl A.a ((ops (concrete hn)).lc f)) := by
  apply kraus_scl_psd hn
  rw [Spin.Mixed.lc_eq _ hn]
  exact (concrete hn).zero_le_iff.mp
    (Spin.Mixed.corrector_range _ (Spin.Mixed.raw_nonneg (concrete hn) hn f)).1

theorem kraus_bin (hn : 3 ≤ n) (b : Binary n) :
    BiKraus (concrete (by omega : 2 ≤ n)) ((alg (model hn) (scalar 1)).bin b) := by
  have hn2 : 2 ≤ n := by omega
  let R := concrete hn2
  cases b with
  | seed t =>
    exact ⟨_, _, kraus_scl_projector hn2 (Spin.Mixed.proj_pos R hn2 t),
      kraus_scl_projector hn2 (Spin.Mixed.proj_neg R hn2 t), fun _ _ => rfl⟩
  | add => exact ⟨_, _, .ident, .ident, fun _ _ => rfl⟩
  | pack i j =>
    exact ⟨_, _, kraus_scl_projector hn2 (compress_P_I hn2 i),
      kraus_scl_projector hn2 (compress_P_I hn2 j), fun _ _ => rfl⟩
  | addLc f => exact ⟨_, _, .ident, kraus_lc hn2 f, fun _ _ => rfl⟩

#print axioms kraus_scalar_part
#print axioms kraus_ellP
#print axioms kraus_ellQ
#print axioms kraus_scl_psd
#print axioms kraus_lc
#print axioms kraus_bin

end CCV.Congruence
