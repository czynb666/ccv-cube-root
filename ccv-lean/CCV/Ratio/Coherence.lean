import CCV.Ratio.Operator

namespace CCV.Ratio

private theorem rs_reverse (n : Nat) (f : Seq) :
    rs n (fun i => f (n-1-i)) = rs n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rs_head, rs_succ n f, Rat.add_comm (rs n f), Nat.sub_zero, Nat.succ_sub_one]
    congr 1
    refine Eq.trans ?_ ih
    apply rs_congr
    intro i _
    exact congrArg f (by omega)

theorem conv_comm (c d : Seq) (k : Nat) : conv c d k = conv d c k := by
  rw [conv, conv, ← rs_reverse (k+1) (fun i => d i * c (k-i))]
  apply rs_congr
  intro i hi
  rw [Nat.succ_sub_one, Nat.sub_sub_self (Nat.le_of_lt_succ hi), Rat.mul_comm]

variable {B K m i : Nat} {c d c' d' : Seq} {s : Rat} {g : Nat → Row} {q : Seq}

theorem Recip.flip (hr : Recip B c d) (hc : c 0 = 1) : Recip B d c := by
  apply (recip_iff_conv hr.1).mpr
  intro k hk
  rw [conv_comm]
  exact (recip_iff_conv hc).mp hr k hk

theorem T_inverse_rev (hc : c 0 = 1) (hr : Recip B c d) (hs : 0 < s) (x : Vec) :
    Same B (T B d (1/s) (T B c s x)) x := by
  have hpos : 0 < 1/s := by rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr hs
  have h := T_inverse hr.1 (hr.flip hc) hpos x
  rw [show 1/(1/s) = s by simp only [Rat.div_def, Rat.one_mul, Rat.inv_inv]] at h
  exact h

-- Uniqueness uses the strict decrease n-i < n+1, not an infinite series identity.
theorem Recip.agree (h : Recip B c d) (h' : Recip K c' d') (hBK : B ≤ K)
    (he : Agree B c c') : Agree B d d' := by
  intro k hk
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => exact h.1.trans h'.1.symm
    | succ n =>
      rw [h.2 n hk, h'.2 n (Nat.le_trans hk hBK), he (n+1) hk]
      congr 1
      apply rs_congr
      intro j hj
      rw [he (j+1) (by omega), ih (n-j) (by omega) (by omega)]

theorem equations_agree {u v : Nat → Seq} (ht : Topo m g) (hBK : B ≤ K)
    (hu : ∀ j, j < m → Equation B u j (q j) (g j))
    (hv : ∀ j, j < m → Equation K v j (q j) (g j))
    (hi : i < m) : Agree B (u i) (v i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have he := ht i hi
    have a := hu i hi
    have b := hv i hi
    cases e : g i <;> rw [e, Equation] at a b <;> rw [e] at he
    · exact fun k hk => (a k hk).trans (b k (Nat.le_trans hk hBK)).symm
    · exact fun k hk => (a k hk).trans (b k (Nat.le_trans hk hBK)).symm
    · exact a.agree b hBK (ih _ he (Nat.lt_trans he hi))
    · intro k hk
      rw [a k hk, b k (Nat.le_trans hk hBK), blend, blend,
        ih _ he.1 (Nat.lt_trans he.1 hi) k hk, ih _ he.2 (Nat.lt_trans he.2 hi) k hk]

/-- Enlarging precision preserves all existing coefficients for the same weights. -/
theorem coeffs_trunc (ht : Topo m g) (hBK : B ≤ K) (hi : i < m) :
    Agree B (coeffs B m g q i) (coeffs K m g q i) :=
  equations_agree ht hBK (fun _ hj => coeffs_spec ht hj) (fun _ hj => coeffs_spec ht hj) hi

theorem poly_unique {u : Nat → Seq} (ht : Topo m g)
    (hu : ∀ j, j < m → Equation B u j (q j) (g j)) (hi : i < m) :
    poly B (u i) = poly B (coeffs B m g q i) := by
  have h := equations_agree ht (Nat.le_refl B) hu (fun _ hj => coeffs_spec ht hj) hi
  apply rs_congr
  intro k hk
  rw [h k (Nat.le_of_lt_succ hk)]

#print axioms conv_comm
#print axioms T_inverse_rev
#print axioms equations_agree
#print axioms coeffs_trunc
#print axioms poly_unique

end CCV.Ratio
