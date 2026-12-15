import CCV.Ball.Base

namespace CCV.Ball

variable {V : Type} [Space V] {X T : V → V} {l D : Rat}

private theorem readB (hX : SA X) (u v : V) :
    B l X T u v = b l * (q X u + q X v) - 2 * (ip v (T u) - a l * ip v (X u)) := by
  have h : ip u (X v) = ip v (X u) := (hX u v).trans (ip_symm _ _)
  unfold B b a q
  rw [ip_add_left, ip_sub_left, hX u (addV u v), hX v (addV u v),
    hX u (subV u v), hX v (subV u v), ip_add_right, ip_add_right,
    ip_sub_right, ip_sub_right, ← hX u u, ← hX v v, ← hX u v, ← hX v u, h]
  grind

/-- Test both signs of the second vector. No symmetry or linearity of T is needed. -/
theorem InBall.signed_test (h : InBall l X T) (hX : SA X) (u v : V) :
    -b l * (q X u + q X v) ≤ 2 * (ip v (T u) - a l * ip v (X u)) ∧
    2 * (ip v (T u) - a l * ip v (X u)) ≤ b l * (q X u + q X v) := by
  have hp := h u v
  have hm := h u (smulV (-1) v)
  have hv : q X (smulV (-1) v) = q X v := by
    unfold q
    rw [ip_smul_left, hX, ip_smul_right, ← hX]
    grind
  rw [readB hX] at hp hm
  rw [hv, ip_smul_left, ip_smul_left] at hm
  grind

theorem InBall.sandwich (h : InBall l X T) (hX : SA X) : Sandwich l X T := by
  intro u
  have ht := h.signed_test hX u u
  unfold a b q at ht
  unfold q
  grind

theorem InBall.orthogonal (h : InBall l X T) (hX : SA X) {u v : V}
    (he : q X v = q X u) (ho : ip v (X u) = 0) :
    -b l * q X u ≤ ip v (T u) ∧ ip v (T u) ≤ b l * q X u := by
  have ht := h.signed_test hX u v
  rw [ho, he] at ht
  grind

theorem read_inv_le (hl : 5/12 ≤ l) : 1/l ≤ 12/5 := by
  have hp : 0 < l := by grind
  apply Rat.le_of_mul_le_mul_right _ hp
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)]
  grind

theorem b_le_119 (hl : 5/12 ≤ l) : b l ≤ 119/120 := by
  have := read_inv_le hl
  unfold b
  grind

variable {W : Type} [Space W] {A s : W → W} {C : Nat → W → W} {L : Nat}

/-- Only the two diagonal quadratic tests on the star are needed for the endpoint. -/
theorem InBall.star_sandwich (h : InBall l X T) (hX : SA X) (star : W → V)
    (hx : ∀ z, q X (star z) = q A z) (hs : ∀ z, q T (star z) = q s z) :
    Sandwich l A s := by
  intro z
  have ht := h.sandwich hX (star z)
  rwa [hx, hs] at ht

/-- Evaluation at 1/8 using exactly the first M coefficient maps. -/
def eval8 : Nat → (Nat → W → W) → W → W
  | 0, _, z => smulV 0 z
  | m+1, c, z => addV (eval8 m c z) (smulV ((1/8 : Rat)^m) (c m z))

def ordinaryProj : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | m+1, f => ordinaryProj m f + (1/4 : Rat)^m * f m

/-- Test data for M=L+1. Only the zero input column, the star diagonal and
    their X-geometry are required. The projection law is before truncation. -/
structure SlotTests (L : Nat) (X T : V → V) (A : W → W) (C : Nat → W → W) (s : W → W) where
  slot : Nat → W → V
  star : W → V
  diag (k) : k ≤ L → ∀ z, q X (slot k z) = q A z
  diagStar (z) : q X (star z) = q A z
  orth (k) : 0 < k → k ≤ L → ∀ z, ip (slot k z) (X (slot 0 z)) = 0
  orthStar (z) : ip (star z) (X (slot 0 z)) = 0
  endpoint (z) : q T (star z) = q s z
  column (k) : k ≤ L → ∀ z, ip (slot k z) (T (slot 0 z)) = (1/2 : Rat)^k * q (C k) z
  project (z) : q s z = ordinaryProj (L+1) (fun k => ip (slot k z) (T (slot 0 z))) +
    (1/4 : Rat)^L * ip (star z) (T (slot 0 z))

private theorem read_unscale {p t y : Rat} (k : Nat) (hp : 0 ≤ p) (hpt : p*t = 1)
    (hl : 5/12 ≤ l) (hA : PSD A) (hD : Upper D A) (z : W)
    (h : -b l * q A z ≤ t^k * y ∧ t^k * y ≤ b l * q A z) :
    -(D * p^k) * N z ≤ y ∧ y ≤ D * p^k * N z := by
  have hz := hA z
  have hx := hD z
  have hb := Rat.mul_le_mul_of_nonneg_right (b_le_119 hl) hz
  have hc : -(D * N z) ≤ t^k * y ∧ t^k * y ≤ D * N z := by grind
  have he : p^k * (t^k * y) = y := by
    rw [← Rat.mul_assoc, ← Lean.Grind.CommSemiring.mul_pow, hpt,
      Lean.Grind.Semiring.one_pow, Rat.one_mul]
  have lo := Rat.mul_le_mul_of_nonneg_left hc.1 (Rat.pow_nonneg (n := k) hp)
  have hi := Rat.mul_le_mul_of_nonneg_left hc.2 (Rat.pow_nonneg (n := k) hp)
  rw [he] at lo hi
  grind

namespace SlotTests

variable (r : SlotTests L X T A C s)

theorem eval_column (m : Nat) (hm : m ≤ L+1) (z : W) :
    ordinaryProj m (fun k => ip (r.slot k z) (T (r.slot 0 z))) = q (eval8 m C) z := by
  induction m with
  | zero => rw [ordinaryProj, q, eval8, ip_smul_right, Rat.zero_mul]
  | succ m ih =>
    rw [ordinaryProj, ih (by omega), r.column m (by omega), ← Rat.mul_assoc,
      ← Lean.Grind.CommSemiring.mul_pow, show (1/4 : Rat) * (1/2) = 1/8 by decide +kernel]
    unfold q
    simp only [eval8, ip_add_right, ip_smul_right]

theorem tail_identity (z : W) :
    (4 : Rat)^L * (q s z - q (eval8 (L+1) C) z) = ip (r.star z) (T (r.slot 0 z)) := by
  rw [r.project, r.eval_column (L+1) (Nat.le_refl _),
    show ∀ x y : Rat, x + y - x = y by grind, ← Rat.mul_assoc,
    ← Lean.Grind.CommSemiring.mul_pow, show (4 : Rat) * (1/4) = 1 by decide +kernel,
    Lean.Grind.Semiring.one_pow, Rat.one_mul]

include r

theorem center (h : InBall l X T) (hX : SA X) : Sandwich l A (C 0) := by
  apply h.star_sandwich hX (r.slot 0) (r.diag 0 (Nat.zero_le _))
  intro z
  rw [q, r.column 0 (Nat.zero_le _), Rat.pow_zero, Rat.one_mul]

theorem scaled_coeff (h : InBall l X T) (hX : SA X) {k : Nat} (hk : 0 < k) (hkL : k ≤ L)
    (z : W) :
    -b l * q A z ≤ (1/2 : Rat)^k * q (C k) z ∧ (1/2 : Rat)^k * q (C k) z ≤ b l * q A z := by
  have h0 := r.diag 0 (Nat.zero_le _) z
  have ht := h.orthogonal hX ((r.diag k hkL z).trans h0.symm) (r.orth k hk hkL z)
  rwa [h0, r.column k hkL] at ht

theorem scaled_tail (h : InBall l X T) (hX : SA X) (z : W) :
    -b l * q A z ≤ (4 : Rat)^L * (q s z - q (eval8 (L+1) C) z) ∧
    (4 : Rat)^L * (q s z - q (eval8 (L+1) C) z) ≤ b l * q A z := by
  have h0 := r.diag 0 (Nat.zero_le _) z
  have ht := h.orthogonal hX ((r.diagStar z).trans h0.symm) (r.orthStar z)
  rw [r.tail_identity]
  rwa [h0] at ht

theorem coeff (h : InBall l X T) (hX : SA X) (hl : 5/12 ≤ l) (hA : PSD A) (hD : Upper D A)
    {k : Nat} (hk : 0 < k) (hkL : k ≤ L) : Err (D * 2^k) (C k) := by
  have hz (z : W) := read_unscale (p := 2) k (by decide) (by decide +kernel) hl hA hD z
    (r.scaled_coeff h hX hk hkL z)
  exact ⟨fun z => (hz z).1, fun z => (hz z).2⟩

theorem tail (h : InBall l X T) (hX : SA X) (hl : 5/12 ≤ l) (hA : PSD A) (hD : Upper D A) :
    Near (4 * D * (1/4)^(L+1)) s (eval8 (L+1) C) := by
  rw [show 4 * D * (1/4)^(L+1) = D * (1/4)^L by rw [Rat.pow_succ]; grind]
  intro z
  exact read_unscale (p := 1/4) L (by decide +kernel) (by decide +kernel) hl hA hD z
    (r.scaled_tail h hX z)

/-- The weaker uniform estimate also covers the constant coefficient. -/
theorem coeff_all (h : InBall l X T) (hX : SA X) (hl : 5/12 ≤ l) (hA : PSD A) (hD : Upper D A)
    {k : Nat} (hkL : k ≤ L) : Err (3 * D * 2^k) (C k) := by
  cases k with
  | zero =>
    rw [Rat.pow_zero, Rat.mul_one]
    have hz (z : W) : -(3 * D) * N z ≤ q (C 0) z ∧ q (C 0) z ≤ 3 * D * N z := by
      have hn := hA z
      have hd := hD z
      have ht := r.center h hX z
      have hi := Rat.mul_le_mul_of_nonneg_right (read_inv_le hl) hn
      have lo := Rat.mul_nonneg (show 0 ≤ l by grind) hn
      grind
    exact ⟨fun z => (hz z).1, fun z => (hz z).2⟩
  | succ k =>
    have h3 : Upper (3 * D) A := by
      intro z
      have hn := hA z
      have hd := hD z
      grind
    exact r.coeff h hX hl hA h3 (Nat.succ_pos _) hkL

theorem readout (h : InBall l X T) (hX : SA X) (hl : 5/12 ≤ l) (hA : PSD A) (hD : Upper D A) :
    Sandwich l A s ∧ Sandwich l A (C 0) ∧
    (∀ k, 0 < k → k ≤ L → Err (D * 2^k) (C k)) ∧
    Near (4 * D * (1/4)^(L+1)) s (eval8 (L+1) C) :=
  ⟨h.star_sandwich hX r.star r.diagStar r.endpoint, r.center h hX,
    fun _ hk hkL => r.coeff h hX hl hA hD hk hkL, r.tail h hX hl hA hD⟩

end SlotTests

#print axioms InBall.signed_test
#print axioms InBall.sandwich
#print axioms InBall.orthogonal
#print axioms b_le_119
#print axioms InBall.star_sandwich
#print axioms SlotTests.eval_column
#print axioms SlotTests.tail_identity
#print axioms SlotTests.center
#print axioms SlotTests.scaled_coeff
#print axioms SlotTests.scaled_tail
#print axioms SlotTests.coeff
#print axioms SlotTests.tail
#print axioms SlotTests.coeff_all
#print axioms SlotTests.readout

end CCV.Ball
