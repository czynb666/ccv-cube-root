import CCV.Defect.Run

namespace CCV.Defect

def InRange (j : Nat) (x : Rat) : Prop := tau j ≤ x ∧ x ≤ (2 : Rat)^j

def Stored (B j : Nat) (x : Rat) : Prop :=
  ∃ (e : Int) (n : Nat), -(j : Int) ≤ e ∧ e ≤ (j : Int) ∧
    2^(B-1) ≤ n ∧ n < 2^B ∧ x = (n : Rat) * ((2 : Rat)^e / (2 : Rat)^(B-1))

variable {m B j v : Nat} {x t : Rat} {G : Net} {P : Values → Values}

theorem InRange.pos (h : InRange j x) : 0 < x :=
  Rat.not_le.mp fun hk => Rat.not_le.mpr (binary_pos j) (Rat.le_trans h.1 hk)

theorem InRange.step (h : InRange j x) (lo : 1/2 ≤ t) (hi : t ≤ 2) :
    InRange (j+1) (x*t) := by
  unfold InRange
  rw [binary_succ, Rat.pow_succ]
  exact ⟨Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h.1 (by decide +kernel))
      (Rat.mul_le_mul_of_nonneg_left lo (Rat.le_of_lt h.pos)),
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hi (Rat.le_of_lt h.pos))
      (Rat.mul_le_mul_of_nonneg_right h.2 (by decide))⟩

theorem run_window (hg : Ordered G m) (hp : Pointwise G m B P) (hb : 1 ≤ B)
    (hu : tau B ≤ 1 / 32) (j : Nat) (hv : v < m) : InRange j (run G B P j v) := by
  induction j with
  | zero => change InRange 0 1; unfold InRange tau; decide +kernel
  | succ i ih =>
    obtain ⟨_, s, hs⟩ := one_round hg hp hb hu (run_pos hg hp hb hu i)
    have t := (hs v hv).mult
    have h := ih.step t.lo t.hi
    rw [Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt ih.pos)] at h
    exact h

theorem product_window (hg : Ordered G m) (hp : Pointwise G m B P) (hb : 1 ≤ B)
    (hu : tau B ≤ 1 / 32) (j : Nat) (hv : v < m) :
    InRange (j+1) (productAt G B P (run G B P j) v) := by
  have hy := run_pos hg hp hb hu j
  obtain ⟨s, hs⟩ := hp _ (fun _ hi => weights_range hg hy B hi)
  obtain ⟨lo, hi⟩ := (hs v hv).2.poly_range hu
  exact (run_window hg hp hb hu j hv).step lo (Rat.le_trans hi (by decide +kernel))

theorem stored_one (hb : 1 ≤ B) : Stored B 0 1 := by
  refine ⟨0, 2^(B-1), by decide, by decide, Nat.le_refl _,
    Nat.pow_lt_pow_right (by decide) (by omega), ?_⟩
  rw [Rat.natCast_pow, Rat.natCast_ofNat, show (2 : Rat)^(0 : Int) = 1 by decide +kernel,
    Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (by decide)))]

theorem run_stored (hg : Ordered G m) (hp : Pointwise G m B P) (hb : 1 ≤ B)
    (hu : tau B ≤ 1 / 32) (j : Nat) (hv : v < m) : Stored B j (run G B P j v) := by
  cases j with
  | zero => exact stored_one hb
  | succ i =>
    have h := product_window hg hp hb hu i hv
    exact truncSig_binary hb h.1 h.2

/-- Shift the significand to the common binary point used in a weight computation. -/
theorem Stored.align (h : Stored B j x) :
    ∃ a : Nat, 0 < a ∧ a < 2^(B+2*j) ∧ x * (2 : Rat)^(B-1+j) = a := by
  obtain ⟨e, n, lo, hi, hn, hn', eq⟩ := h
  let k := (e + j).toNat
  have he : (k : Int) = e + j := by omega
  have hk : k ≤ 2*j := by omega
  refine ⟨n*2^k, Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hn)
    (Nat.pow_pos (by decide)), ?_, ?_⟩
  · rw [Nat.pow_add]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hn' (Nat.pow_pos (by decide)))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk))
  · have hpow : (2 : Rat)^(B-1+j) = (2 : Rat)^(B-1) * (2 : Rat)^j := by
      rw [← sigPow_nat, ← sigPow_nat, ← sigPow_nat, Int.natCast_add, sigPow_add]
    rw [eq, hpow, ← Rat.mul_assoc, Rat.mul_assoc (n : Rat),
      Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (by decide))), Rat.mul_assoc,
      Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat, ← sigPow_nat k, he,
      sigPow_add, sigPow_nat]
    rfl

#print axioms run_window
#print axioms product_window
#print axioms run_stored
#print axioms Stored.align

end CCV.Defect
