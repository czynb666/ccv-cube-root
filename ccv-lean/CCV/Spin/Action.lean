import CCV.Spin.ActionOrder

namespace CCV.Spin

open CCV.Ball

variable {n : Nat} {V : Type} [Space V] (R : Rep n V) {A B S C D : Mat n}

private theorem Rep.quadratic_test (ha : PSD (R.op A)) (x : V) (b : Rat) :
    q (R.op A) x ≤ b ↔ ∀ y, 2 * ip y (R.op A x) ≤ q (R.op A) y + b := by
  constructor
  · intro h y
    have e := ha (subV y x)
    unfold q at e h ⊢
    rw [R.op_subV, ip_sub_left, ip_sub_right, ip_sub_right, R.op_sa A x y,
      ip_symm (R.op A x) y] at e
    grind
  · intro h
    have e := h x
    unfold q at e ⊢
    grind

/-- A test through a partial inverse only needs solutions on the range of S. -/
theorem Rep.variational_le (ha : PSD (R.op A)) (T : V → V)
    (ht : ∀ u, R.op A (T u) = R.op S u) (hc : ∀ u, R.op S (T u) = R.op C u) :
    R.LE C B ↔ ∀ u v, 2 * ip v (R.op S u) ≤ q (R.op A) v + q (R.op B) u := by
  unfold LE
  apply forall_congr'
  intro u
  have e : q (R.op A) (T u) = q (R.op C) u := by
    rw [q, ht, R.op_sa S, hc, ip_symm]; rfl
  rw [← e, R.quadratic_test ha, ht]

theorem Rep.compress_inv_le_iff (ha : R.PD A) :
    R.LE (compress S (inv A)) B ↔
      ∀ u v, 2 * ip v (R.op S u) ≤ q (R.op A) v + q (R.op B) u :=
  R.variational_le (R.pd_psd ha) (fun u => R.op (inv A) (R.op S u))
    (fun u => (R.inv_pair_of_pd ha).1 (R.op S u)) (fun u => (R.op_compress S (inv A) u).symm)

/-- Switching the two test vectors transfers a compressed inverse bound to a
    lower bound using the inverse on the support, including singular C. -/
theorem Rep.uncompress {t : Rat} (ha : R.PD A) (ht : 0 < t) (hc : PSD (R.op C))
    (hcd : ∀ u, R.op C (R.op D u) = R.op S u)
    (hsd : ∀ u, R.op S (R.op D u) = R.op D u) :
    R.LE (compress S (inv A)) (scl t C) ↔ R.LE (scl t⁻¹ D) A := by
  have hp : PSD (R.op (scl t C)) := by
    intro u
    rw [R.q_scl]
    exact Rat.mul_nonneg (Rat.le_of_lt ht) (hc u)
  have hs (u : V) : R.op (scl t C) (R.op (scl t⁻¹ D) u) = R.op S u := by
    rw [R.op_scl, R.op_scl, R.op_smulV, hcd]
    apply R.ext
    intro v
    rw [ip_smul_right, ip_smul_right, ← Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt ht),
      Rat.one_mul]
  have hd (u : V) : R.op S (R.op (scl t⁻¹ D) u) = R.op (scl t⁻¹ D) u := by
    rw [R.op_scl, R.op_smulV, hsd]
  rw [R.compress_inv_le_iff ha, R.variational_le hp (R.op (scl t⁻¹ D)) hs hd]
  constructor <;> intro h u v <;> rw [R.op_sa S v u, ip_symm (R.op S v) u, Rat.add_comm] <;>
    exact h v u

#print axioms Rep.op_sa
#print axioms Rep.op_jordan
#print axioms Rep.op_compress
#print axioms Rep.inv_pair
#print axioms Rep.det_pos
#print axioms Rep.inv_pd
#print axioms Rep.inv_antitone
#print axioms Rep.variational_le
#print axioms Rep.compress_inv_le_iff
#print axioms Rep.uncompress

end CCV.Spin
