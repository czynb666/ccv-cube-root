import CCV.Spin.Interface
import CCV.Spin.Bounds

namespace CCV.Spin.Mixed

open CCV.Ball CCV.Model CCV.Lift.Mixed

variable {n : Nat} {V : Type} [Space V] (R : Rep n V) {r : Rat}

def seedMat (r : Rat) (S : Mat n) := add (scl r S) (scl r⁻¹ (sub (scalar 1) S))

theorem seedMat_pd {S : Mat n} (hs : jordan S S = S)
    (he : jordan (sub (scalar 1) S) (sub (scalar 1) S) = sub (scalar 1) S)
    (hr : 0 < r) : R.PD (seedMat r S) := by
  intro u hu
  have hq := projector_psd R hs u
  have hp := projector_psd R he u
  have el := R.q_sub (scalar 1) S u
  rw [R.q_scalar, Rat.one_mul] at el
  rw [seedMat, R.q_add, R.q_scl, R.q_scl]
  by_cases h : 0 < q (R.op S) u
  · have := Rat.mul_pos hr h
    have := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hr)) hp
    grind
  · have := Rat.mul_pos (Rat.inv_pos.mpr hr)
      (show 0 < q (R.op (sub (scalar 1) S)) u by grind)
    have := Rat.mul_nonneg (Rat.le_of_lt hr) hq
    grind

theorem seedMat_act {S : Mat n} (hs : jordan S S = S) (r : Rat) (u : V) :
    R.op (seedMat r S) u = addV (smulV r (R.op S u)) (smulV r⁻¹ (subV u (R.op S u))) ∧
    R.op S (R.op (seedMat r S) u) = smulV r (R.op S u) := by
  have h : R.op S (R.op S u) = R.op S u := by rw [← R.op_jordan_self, hs]
  rw [seedMat, R.op_add, R.op_scl, R.op_scl, R.op_sub, R.op_one]
  refine ⟨rfl, ?_⟩
  apply R.ext; intro t
  rw [R.op_addV, R.op_smulV, R.op_smulV, R.op_subV, h, ip_add_right, ip_smul_right r⁻¹,
    ip_sub_right, Rat.sub_self, Rat.mul_zero, Rat.add_zero]

include R

theorem seedMat_inv (hn : 2 ≤ n) {S : Mat n} (hs : jordan S S = S) (hr : 0 < r) :
    inv (seedMat r S) = seedMat r⁻¹ S := by
  have hi (u : V) : R.op (seedMat r S) (R.op (seedMat r⁻¹ S) u) = u := by
    rw [(seedMat_act R hs _ _).1, (seedMat_act R hs _ _).2, (seedMat_act R hs _ u).1, Rat.inv_inv]
    apply R.ext; intro t
    simp only [ip_add_right, ip_smul_right, ip_sub_right]
    have := Rat.mul_inv_cancel _ (Rat.ne_of_gt hr); grind
  have hj := (R.inv_pair (R.det_ne_of_right_inverse hi)).2
  apply R.op_injective hn; funext u
  exact (congrArg (R.op (inv (seedMat r S))) (hi u).symm).trans (hj _)

theorem seedMat_tests (hn : 2 ≤ n) {S : Mat n} (hs : jordan S S = S) (hr : 0 < r) :
    compress S (inv (seedMat r S)) = scl r⁻¹ S ∧
    compress (sub (scalar 1) S) (seedMat r S) = scl r⁻¹ (sub (scalar 1) S) := by
  have h (u : V) : R.op S (R.op S u) = R.op S u := by rw [← R.op_jordan_self, hs]
  rw [seedMat_inv R hn hs hr]
  constructor <;> apply R.op_injective hn <;> funext u
  · rw [R.op_compress, (seedMat_act R hs _ _).2, h, R.op_scl]
  · rw [R.op_compress]
    apply R.ext; intro t
    simp only [R.op_sub, R.op_one, R.op_scl, (seedMat_act R hs r _).1,
      R.op_subV, R.op_addV, R.op_smulV, h, ip_add_right, ip_sub_right, ip_smul_right]
    grind

theorem seed (hn : 2 ≤ n) (hr : 0 < r) (u : Val n) :
    let O := ops R
    let a := O.seed u (scalar r) (O.inv (scalar r))
    O.PD a ∧ O.typed u a ∧
    O.compress (O.proj u) (O.inv a) = O.scale (O.inv (scalar r)) (O.proj u) ∧
    O.compress (O.compl (O.proj u)) a = O.scale (O.inv (scalar r)) (O.compl (O.proj u)) := by
  have hs := (compress_I _).symm.trans (show compress ((ops R).proj u) (scalar 1) = _ from proj_pos R hn u)
  have he := (compress_I _).symm.trans (show compress ((ops R).compl ((ops R).proj u)) (scalar 1) = _
    from proj_neg R hn u)
  dsimp only
  rw [show (ops R).inv (scalar r) = scalar r⁻¹ from inv_scalar r]
  refine ⟨(pd_iff R hn).mpr (seedMat_pd R hs he hr), ?_, seedMat_tests R hn hs hr⟩
  change (ops R).typed u (seedMat r ((ops R).proj u))
  cases u with
  | plane => trivial
  | bit b =>
    cases b
    · change (ops R).positive (seedMat r (scalar 0))
      rw [seedMat, compl_zero, scl_scalar, scl_scalar, add_scalar, Rat.mul_zero, Rat.mul_one,
        Rat.zero_add]
      exact pos_scalar R (Rat.inv_pos.mpr hr)
    · change (ops R).positive (seedMat r (scalar 1))
      rw [seedMat, compl_one, scl_scalar, scl_scalar, add_scalar, Rat.mul_zero, Rat.mul_one,
        Rat.add_zero]
      exact pos_scalar R hr

#print axioms seedMat_pd
#print axioms seedMat_inv
#print axioms seedMat_tests
#print axioms seed

end CCV.Spin.Mixed
