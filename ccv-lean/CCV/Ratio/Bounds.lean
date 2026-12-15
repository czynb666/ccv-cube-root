import CCV.Ratio.Conv

namespace CCV.Ratio

variable {B : Nat} {c : Seq} {s : Rat}

private theorem rs_zeros (n : Nat) : rs n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rs_succ, ih, Rat.add_zero]

private theorem proj_e0 (B : Nat) : proj B e0 = 1 := by
  simp only [proj, e0, rs_head, unit, Nat.succ_ne_zero, ite_true, ite_false,
    Rat.pow_zero, Rat.mul_one, Rat.mul_zero, rs_zeros, Rat.add_zero]

/-- The star slot records the residual of the degree-B polynomial exactly. -/
theorem T_e0 (B : Nat) (c : Seq) (s : Rat) :
    T B c s e0 = ⟨scaled c, (4 : Rat) ^ B * (s - poly B c)⟩ := by
  have hp : rs (B+1) (fun k => (1/4 : Rat)^k * scaled c k) = poly B c := by
    apply rs_congr
    intro k _
    rw [scaled, ← Rat.mul_assoc, ← Lean.Grind.CommSemiring.mul_pow,
      show (1/4 : Rat) * (1/2) = 1/8 by decide +kernel]
  simp only [T, show e0.xs = unit from rfl, funext (conv_unit (scaled c)),
    proj_e0, Rat.mul_one, hp]

private theorem F_e0 (B : Nat) (y : Vec) (h : y.xs 0 = 1) :
    F B e0 y = 1 - (2 * rs B (fun i => y.xs (i+1) ^ 2) + 2 * y.star ^ 2) := by
  have sz (x : Rat) : x - 0 = x := by grind
  simp only [F, N, subV, e0, rs_head, unit, Nat.succ_ne_zero, ite_true, ite_false, h,
    Rat.sub_self, sz, Rat.zero_mul, Rat.one_mul, rs_zeros, Rat.add_zero,
    Rat.zero_add, Rat.mul_add]
  simp only [show ∀ x : Rat, x * x = x ^ 2 by grind]

/-- Positive-order coefficients and the separate star slot share one budget. -/
theorem extract_squares (hc : c 0 = 1) (hf : 0 ≤ F B e0 (T B c s e0)) :
    2 * rs B (fun i => scaled c (i+1) ^ 2) + 2 * ((4 : Rat)^B * (s - poly B c)) ^ 2 ≤ 1 := by
  have h0 : scaled c 0 = 1 := by rw [scaled, Rat.pow_zero, Rat.one_mul, hc]
  rw [T_e0, F_e0 B _ h0] at hf
  grind

private theorem sq_nonneg (x : Rat) : 0 ≤ x ^ 2 := by
  by_cases h : 0 ≤ x
  · have := Rat.mul_nonneg h h
    grind
  · have h' : 0 ≤ -x := by grind
    have := Rat.mul_nonneg h' h'
    grind

private theorem sq_interval {x : Rat} (h : x ^ 2 ≤ 1) : -1 ≤ x ∧ x ≤ 1 := by
  have := sq_nonneg (x + 1)
  have := sq_nonneg (x - 1)
  grind

private theorem unscale {a b x : Rat} (k : Nat) (ha : 0 ≤ a) (hab : a * b = 1)
    (h : (b ^ k * x) ^ 2 ≤ 1) : -a ^ k ≤ x ∧ x ≤ a ^ k := by
  have e : a ^ k * (b ^ k * x) = x := by
    rw [← Rat.mul_assoc, ← Lean.Grind.CommSemiring.mul_pow, hab,
      Lean.Grind.Semiring.one_pow, Rat.one_mul]
  have h₁ := Rat.mul_le_mul_of_nonneg_left (sq_interval h).1 (Rat.pow_nonneg (n := k) ha)
  have h₂ := Rat.mul_le_mul_of_nonneg_left (sq_interval h).2 (Rat.pow_nonneg (n := k) ha)
  rw [e] at h₁ h₂
  grind

private theorem sq_le_sum (f : Seq) {k n : Nat} (hk : k < n) :
    f k ^ 2 ≤ rs n (fun i => f i ^ 2) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rs_succ]
    by_cases he : k = n
    · subst k
      have hn : 0 ≤ rs n (fun i => f i ^ 2) := rs_nonneg (fun _ _ => sq_nonneg _)
      grind
    · have := ih (by omega)
      have := sq_nonneg (f n)
      grind

theorem extract_bounds (hc : c 0 = 1) (hf : 0 ≤ F B e0 (T B c s e0)) :
    (∀ k, k ≤ B → -(2 : Rat)^k ≤ c k ∧ c k ≤ (2 : Rat)^k) ∧
      (-(1/4 : Rat)^B ≤ poly B c - s ∧ poly B c - s ≤ (1/4 : Rat)^B) := by
  have h := extract_squares hc hf
  have hs : 0 ≤ rs B (fun i => scaled c (i+1) ^ 2) := rs_nonneg (fun _ _ => sq_nonneg _)
  have ht := sq_nonneg ((4 : Rat)^B * (s - poly B c))
  constructor
  · intro k hk
    cases k with
    | zero => rw [hc, Rat.pow_zero]; decide
    | succ i =>
      have hi := sq_le_sum (fun j => scaled c (j+1)) (k := i) (n := B) hk
      have hsq : scaled c (i+1) ^ 2 ≤ 1 := by grind
      exact unscale (a := 2) (b := 1/2) (i+1) (by decide) (by decide +kernel) hsq
  · have hsq : ((4 : Rat)^B * (s - poly B c)) ^ 2 ≤ 1 := by grind
    have := unscale (a := 1/4) B (by decide +kernel) (by decide +kernel) hsq
    grind

#print axioms T_e0
#print axioms extract_squares
#print axioms extract_bounds

end CCV.Ratio
