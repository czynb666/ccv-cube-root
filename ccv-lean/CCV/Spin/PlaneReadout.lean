import CCV.Spin.PlaneCoord

namespace CCV.Spin

variable {n : Nat}

theorem ellP_scalar (i : Fin n) (t : Rat) : ellP i (scalar t) = t := by
  simp only [ellP, scalar, dot_zero_right, Rat.add_zero]

theorem ellQ_scalar (i : Fin n) (t : Rat) : ellQ i (scalar t) = t := by
  simp only [ellQ, scalar, dot_zero_right]; grind

theorem ellP_hat (i : Fin n) (A : Mat n) : ellP i (hat A) = ellQ i A := by
  simp only [ellP, ellQ, hat, dot_neg_right]; grind

theorem ellQ_hat (i : Fin n) (A : Mat n) : ellQ i (hat A) = ellP i A := by
  simp only [ellP, ellQ, hat, dot_neg_right]; grind

theorem ellP_add (i : Fin n) (A B : Mat n) : ellP i (add A B) = ellP i A + ellP i B := by
  simp only [ellP, add, dot_plus_right]; grind

theorem ellQ_add (i : Fin n) (A B : Mat n) : ellQ i (add A B) = ellQ i A + ellQ i B := by
  simp only [ellQ, add, dot_plus_right]; grind

theorem ellP_sub (i : Fin n) (A B : Mat n) : ellP i (sub A B) = ellP i A - ellP i B := by
  simp only [ellP, sub, dot_sub_right]; grind

theorem ellQ_sub (i : Fin n) (A B : Mat n) : ellQ i (sub A B) = ellQ i A - ellQ i B := by
  simp only [ellQ, sub, dot_sub_right]; grind

theorem ellP_scl (i : Fin n) (t : Rat) (A : Mat n) : ellP i (scl t A) = t * ellP i A := by
  simp only [ellP, scl, dot_scale_right, Rat.mul_add]

theorem ellQ_scl (i : Fin n) (t : Rat) (A : Mat n) : ellQ i (scl t A) = t * ellQ i A := by
  simp only [ellQ, scl, dot_scale_right]; grind

theorem ellP_inv (i : Fin n) (A : Mat n) : ellP i (inv A) = ellQ i A / det A := by
  rw [inv, ellP_scl, ellP_hat, Rat.div_def, Rat.mul_comm]

theorem ellQ_inv (i : Fin n) (A : Mat n) : ellQ i (inv A) = ellP i A / det A := by
  rw [inv, ellQ_scl, ellQ_hat, Rat.div_def, Rat.mul_comm]

variable {A B : Mat n}

theorem Centered.ext_ell (hn : 2 ≤ n) (ha : Centered A) (hb : Centered B)
    (hp : ∀ i, ellP i A = ellP i B) (hq : ∀ i, ellQ i A = ellQ i B) : A = B := by
  have h (i : Fin n) : A.a = B.a ∧ A.z i = B.z i := by
    have p := hp i
    have q := hq i
    rw [ellP_centered i ha, ellP_centered i hb] at p
    rw [ellQ_centered i ha, ellQ_centered i hb] at q
    constructor
    · grind
    · have e : A.z i * d n = B.z i * d n := by grind
      have he := congrArg (fun r => r * (d n)⁻¹) e
      simpa only [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt (d_pos hn)), Rat.mul_one]
        using he
  exact Mat.ext (h ⟨0, by omega⟩).1 (fun i => (h i).2)

/-- The omitted vector coordinate is determined even when it is not the last one. -/
theorem Centered.ext_except (k : Fin n) (ha : Centered A) (hb : Centered B)
    (h : A.a = B.a) (hz : ∀ i, i ≠ k → A.z i = B.z i) : A = B := by
  have e : (fun i => A.z i - B.z i) = Four.spike k (A.z k - B.z k) := by
    funext i
    by_cases hi : i = k
    · subst i; rw [Four.spike, ite_eq_left rfl]
    · rw [Four.spike, ite_eq_right hi, hz i hi, Rat.sub_self]
  have hs := congrArg Four.sum e
  rw [Four.sum_sub, Four.sum_spike, ha, hb] at hs
  apply Mat.ext h
  intro i
  by_cases hi : i = k
  · subst i; grind
  · exact hz i hi

#print axioms ellP_inv
#print axioms ellQ_inv
#print axioms Centered.ext_ell
#print axioms Centered.ext_except

end CCV.Spin
