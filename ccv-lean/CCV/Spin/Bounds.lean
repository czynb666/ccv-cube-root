import CCV.Spin.Correction
import CCV.Spin.ConeMix
import CCV.Ball.Endpoint

namespace CCV.Spin

open CCV.Ball

variable {n : Nat} {V : Type} [Space V] (R : Rep n V) {A : Mat n} {D : Rat}

theorem Rep.ellP_test (hn : 2 ≤ n) (i : Fin n) (A : Mat n) :
    ellP i A = 2 * q (R.op A) (R.op (P i) R.f) := by
  rw [← R.q_compress, compress_P hn, R.q_f]
  change _ = 2 * (ellP i A * (1/2)); grind

theorem Rep.ellQ_test (hn : 2 ≤ n) (i : Fin n) (A : Mat n) :
    ellQ i A = 2 * q (R.op A) (R.op (Q i) R.f) := by
  rw [← R.q_compress, compress_Q hn, R.q_f]
  change _ = 2 * (ellQ i A * (1/2)); grind

theorem Rep.coordinate_bound (hn : 2 ≤ n) (hc : Centered A) (h : Err D (R.op A)) (i : Fin n) :
    (-D ≤ A.a ∧ A.a ≤ D) ∧ (-D ≤ A.z i ∧ A.z i ≤ D) := by
  have hD : 0 ≤ D := by
    have lo := h.1 R.f
    have hi := h.2 R.f
    rw [R.unit] at lo hi; grind
  have hd : 1 ≤ d n := by have := half_lt_sigma hn; unfold d; grind
  have hp := R.ellP_test hn i (scalar 1)
  have hq := R.ellQ_test hn i (scalar 1)
  rw [ellP_scalar, R.q_scalar, Rat.one_mul] at hp
  rw [ellQ_scalar, R.q_scalar, Rat.one_mul] at hq
  refine coordinate_width hD h hd R.f _ _ R.unit hp.symm hq.symm (R.q_f _).symm ?_
  rw [← R.ellP_test hn, ← R.ellQ_test hn, ellP_centered i hc, ellQ_centered i hc]
  grind

theorem Rep.G_err (hn : 2 ≤ n) (i : Fin n) : Err 1 (R.op (G i)) := by
  have hp (u : V) := Mixed.projector_psd R (P_sq hn i) u
  have hq (u : V) := Mixed.projector_psd R (Q_sq hn i) u
  constructor <;> intro u
  · have h := hp u
    rw [P_eq, R.q_scl, R.q_add, R.q_scalar] at h; grind
  · have h := hq u
    rw [← compl_P, P_eq, R.q_sub, R.q_scl, R.q_add, R.q_scalar] at h; grind

theorem Rep.pack_pd (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) {x y : Rat}
    (hx : 0 < x) (hy : 0 < y) : R.PD (Spin.add (scl x (P i)) (scl y (P j))) := by
  apply R.pd_of_pos
  · change 0 < x * (1/2) + y * (1/2); grind
  · rw [det_pack_P hn hij]; exact Rat.mul_pos (Four.sigma_pos hn) (Rat.mul_pos hx hy)

theorem Rep.pack_bounds (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    Lower (1/4) (R.op (Spin.add (P i) (P j))) ∧ Upper (7/4) (R.op (Spin.add (P i) (P j))) := by
  let A := Spin.add (P i) (P j)
  have ha : A.a = 1 := by change 1/2 + (1/2 : Rat) = 1; grind
  have hd : det A = Four.sigma n := by
    simpa only [scl_one, Rat.mul_one] using det_pack_P hn hij 1 1
  have hs := half_lt_sigma hn
  unfold det at hd
  have lo : R.LE (scalar (1/4)) A := by
    rw [R.le_iff]; simp only [sub, scalar, det, dot_sub_left, dot_sub_right,
      dot_zero_left, dot_zero_right]; grind
  have hi : R.LE A (scalar (7/4)) := by
    rw [R.le_iff]; simp only [sub, scalar, det, dot_sub_left, dot_sub_right,
      dot_zero_left, dot_zero_right]; grind
  constructor <;> intro u
  · rw [← R.q_scalar]; exact lo u
  · rw [← R.q_scalar]; exact hi u

/-- Rational sum-of-squares decomposition of the correction row. -/
theorem Rep.corrector_decomposition {B : Mat n} (hb : R.LE (scalar 0) B) :
    let K := inv (Spin.add B (scalar 1))
    let E := Mixed.corrector B
    ∀ u, q (R.op E) u = q (R.op B) (R.op K u) + N (R.op E u) := by
  let K := inv (Spin.add B (scalar 1))
  have h : R.PD (Spin.add B (scalar 1)) := by
    intro u hu
    rw [R.q_add, R.q_scalar]; have := R.zero_le_iff.mp hb u; grind
  intro _ _ u
  have hk : R.op (Spin.add B (scalar 1)) (R.op K u) = u := (R.inv_pair_of_pd h).1 u
  rw [R.op_add, R.op_one] at hk
  have he := congrArg (ip (R.op K u)) hk
  rw [ip_add_right, ip_symm (R.op K u) u] at he
  change ip u (R.op (sub (scalar 1) K) u) = q (R.op B) (R.op K u) + N (R.op (sub (scalar 1) K) u)
  rw [R.op_sub, R.op_one, N, ip_sub_left, ip_sub_right, ip_sub_right,
    ip_symm (R.op K u) u, q]
  grind

#print axioms Rep.ellP_test
#print axioms Rep.ellQ_test
#print axioms Rep.coordinate_bound
#print axioms Rep.G_err
#print axioms Rep.pack_pd
#print axioms Rep.pack_bounds
#print axioms Rep.corrector_decomposition

end CCV.Spin
