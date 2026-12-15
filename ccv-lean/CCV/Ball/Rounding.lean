import CCV.Ball.Layout
import CCV.Ball.Stage

namespace CCV.Ball

variable {V : Type} [Space V] {Y P S : V → V} {τ D : Rat} {m : Nat}

/-- There are m+1 independent coordinates: one scalar and m vector entries.
    The last vector error is minus the sum of the independent vector errors.
    Grouping it with each entry gives the test against G_i - G_m below. -/
structure Rounding (m : Nat) (τ : Rat) (Y P : V → V) where
  scalar : Rat
  coord : Nat → Rat
  G : Nat → V → V
  scalar_half : -τ/2 ≤ scalar ∧ scalar ≤ τ/2
  coord_half (i : Nat) : i < m → -τ/2 ≤ coord i ∧ coord i ≤ τ/2
  unit (i : Nat) : i ≤ m → Err 1 (G i)
  expand (v : V) : q Y v - q P v = scalar * N v +
    total m (fun i => coord i * (q (G i) v - q (G m) v))

private theorem coord_error {x a b u : Rat} (hx : -τ/2 ≤ x ∧ x ≤ τ/2)
    (ha : -u ≤ a ∧ a ≤ u) (hb : -u ≤ b ∧ b ≤ u) (hu : 0 ≤ u) :
    -τ*u ≤ x*(a-b) ∧ x*(a-b) ≤ τ*u := by
  have hx₁ := Rat.mul_le_mul_of_nonneg_right hx.1 hu
  have hx₂ := Rat.mul_le_mul_of_nonneg_right hx.2 hu
  by_cases h : 0 ≤ x
  · have h₁ := Rat.mul_le_mul_of_nonneg_left (show -2*u ≤ a-b by grind) h
    have h₂ := Rat.mul_le_mul_of_nonneg_left (show a-b ≤ 2*u by grind) h
    grind
  · have h' : 0 ≤ -x := by grind
    have h₁ := Rat.mul_le_mul_of_nonneg_left (show -2*u ≤ a-b by grind) h'
    have h₂ := Rat.mul_le_mul_of_nonneg_left (show a-b ≤ 2*u by grind) h'
    grind

private theorem total_error {f : Nat → Rat} {u : Rat}
    (h : ∀ i, i < m → -τ*u ≤ f i ∧ f i ≤ τ*u) :
    -(m : Rat)*τ*u ≤ total m f ∧ total m f ≤ (m : Rat)*τ*u := by
  induction m with
  | zero =>
    rw [total, show ((0 : Nat) : Rat) = 0 by decide +kernel]
    grind
  | succ m ih =>
    have h₁ := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have h₂ := h m (Nat.lt_succ_self m)
    rw [total, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 by decide +kernel]
    grind

theorem Rounding.bound (h : Rounding m τ Y P) :
    Near (((↑(m+1) : Rat) - 1/2)*τ) Y P := by
  intro v
  have hu := N_nonneg v
  have hG (i : Nat) (hi : i ≤ m) : -N v ≤ q (h.G i) v ∧ q (h.G i) v ≤ N v := by
    have h₁ := (h.unit i hi).1 v
    have h₂ := (h.unit i hi).2 v
    grind
  have hsum := total_error (m := m) (u := N v) (τ := τ)
    (f := fun i => h.coord i * (q (h.G i) v - q (h.G m) v))
    (fun i hi => coord_error (h.coord_half i hi) (hG i (Nat.le_of_lt hi)) (hG m (Nat.le_refl _)) hu)
  have hs₁ := Rat.mul_le_mul_of_nonneg_right h.scalar_half.1 hu
  have hs₂ := Rat.mul_le_mul_of_nonneg_right h.scalar_half.2 hu
  rw [h.expand, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 by decide +kernel]
  grind

theorem Rounding.with_tail {t : Rat} (h : Rounding m τ Y P) (ht : 0 ≤ τ)
    (hsmall : t ≤ τ) (htail : Near t S P) : Near (2*(↑(m+1) : Rat)*τ) Y S := by
  apply (h.bound.trans htail.symm).mono
  have := Rat.mul_nonneg (Rat.natCast_nonneg (a := m)) ht
  rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 by decide +kernel]
  grind

#print axioms Rounding.bound
#print axioms Rounding.with_tail

end CCV.Ball
