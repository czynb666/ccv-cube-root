import CCV.Series.Base

namespace CCV.Series

variable {p r n : Nat} {x y : Rat}

/-- Reduced denominator divisibility is equivalent to an exact signed numerator. -/
theorem grid_iff : Grid p x ↔ ∃ z : Int, x = (z : Rat) / 2^p := by
  constructor
  · rintro ⟨d, hd⟩
    have e := Rat.num_divInt_den x
    rw [Rat.divInt_eq_div, Rat.intCast_natCast] at e
    have hx : x * (x.den : Rat) = (x.num : Rat) :=
      (congrArg (· * (x.den : Rat)) e.symm).trans
        (Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr x.den_pos)))
    have hp : (2 : Rat)^p = (x.den : Rat) * (d : Rat) := by
      simpa only [Rat.natCast_pow, Rat.natCast_ofNat, Rat.natCast_mul] using
        congrArg (fun t : Nat => (t : Rat)) hd
    refine ⟨x.num * (d : Int), ?_⟩
    rw [Rat.intCast_mul, Rat.intCast_natCast, ← hx, Rat.mul_assoc, ← hp,
      Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.pow_pos (by decide))),
      Rat.mul_one]
  · rintro ⟨z, rfl⟩
    have e : (z : Rat) / 2^p = mkRat z (2^p) := by
      rw [← Rat.divInt_ofNat, Rat.divInt_eq_div, Rat.intCast_natCast,
        Rat.natCast_pow, Rat.natCast_ofNat]
    rw [Grid, e, Rat.den_mkRat, ite_eq_right (Nat.ne_of_gt (Nat.two_pow_pos p))]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

theorem grid_zero (p : Nat) : Grid p 0 := Nat.one_dvd _

theorem grid_one (p : Nat) : Grid p 1 := Nat.one_dvd _

theorem Grid.mono (hx : Grid p x) (h : p ≤ r) : Grid r x :=
  Nat.dvd_trans hx (Nat.pow_dvd_pow 2 h)

theorem Grid.add (hx : Grid p x) (hy : Grid p y) : Grid p (x+y) := by
  obtain ⟨u, rfl⟩ := grid_iff.mp hx
  obtain ⟨v, rfl⟩ := grid_iff.mp hy
  apply grid_iff.mpr
  refine ⟨u+v, ?_⟩
  rw [Rat.intCast_add, Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]

theorem Grid.neg (hx : Grid p x) : Grid p (-x) := by
  obtain ⟨u, rfl⟩ := grid_iff.mp hx
  apply grid_iff.mpr
  refine ⟨-u, ?_⟩
  rw [Rat.intCast_neg, Rat.div_def, Rat.div_def]
  grind

theorem Grid.sub (hx : Grid p x) (hy : Grid p y) : Grid p (x-y) := by
  rw [show x - y = x + -y by grind]
  exact hx.add hy.neg

theorem Grid.mul (hx : Grid p x) (hy : Grid r y) : Grid (p+r) (x*y) := by
  obtain ⟨u, rfl⟩ := grid_iff.mp hx
  obtain ⟨v, rfl⟩ := grid_iff.mp hy
  have hp : (2 : Rat)^(p+r) = (2 : Rat)^p * (2 : Rat)^r := by
    simpa only [Rat.natCast_pow, Rat.natCast_ofNat, Rat.natCast_mul] using
      congrArg (fun t : Nat => (t : Rat)) (Nat.pow_add 2 p r)
  apply grid_iff.mpr
  refine ⟨u*v, ?_⟩
  rw [Rat.intCast_mul, hp, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
  grind

theorem grid_rs {f : Seq} (h : ∀ i, i < n → Grid p (f i)) : Grid p (rs n f) := by
  induction n with
  | zero => exact grid_zero p
  | succ n ih =>
    rw [rs_succ]
    exact (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))).add (h n (Nat.lt_succ_self n))

variable {B m i k : Nat}

private theorem grid_neg_source (k : Nat) : Grid 0 (neg k) := by
  unfold neg
  induction k with
  | zero => rw [Rat.pow_zero]; exact grid_one _
  | succ k ih => rw [Rat.pow_succ]; exact ih.mul (grid_one 0).neg

-- A reciprocal preserves the input budget per degree: (l+1) + (n-l) = n+1.
private theorem grid_recip {a d : Seq} (hr : Recip B a d)
    (ha : ∀ j, j ≤ B → Grid (j*B*r) (a j)) (hk : k ≤ B) : Grid (k*B*r) (d k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => rw [hr.1]; exact grid_one _
    | succ n =>
      rw [hr.2 n hk]
      apply (ha (n+1) hk).neg.sub
      apply grid_rs
      intro l hl
      have h := (ha (l+1) (by omega)).mul (ih (n-l) (by omega) (by omega))
      rw [← Nat.add_mul, ← Nat.add_mul, show l+1+(n-l) = n+1 by omega] at h
      exact h

variable {g : Nat → Row} {q : Seq} {c : Mat}

-- Keeping the constant term alongside the grid avoids charging B bits at degree zero.
private theorem grid_row (ht : Topo m g) (hq : Quantized B m g q) (hc : Rows B m g q c)
    (hi : i < m) : c i 0 = 1 ∧ ∀ k, k ≤ B → Grid (k*B*(i+1)) (c i k) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have parent (a : Nat) (ha : a < i) :
        c a 0 = 1 ∧ ∀ j, j ≤ B → Grid (j*B*i) (c a j) := by
      obtain ⟨hz, h⟩ := ih a ha (Nat.lt_trans ha hi)
      exact ⟨hz, fun j hj => (h j hj).mono (Nat.mul_le_mul_left _ ha)⟩
    have hp := ht i hi
    have he := hc i hi
    cases e : g i with
    | plus =>
      rw [e, Equation] at he
      refine ⟨(he 0 (Nat.zero_le _)).trans (by simp [pos]), ?_⟩
      intro k hk
      rw [he k hk, pos]
      split
      · exact grid_one _
      · exact grid_zero _
    | minus =>
      rw [e, Equation] at he
      refine ⟨(he 0 (Nat.zero_le _)).trans (by rw [neg, Rat.pow_zero]), ?_⟩
      intro k hk
      rw [he k hk]
      exact (grid_neg_source k).mono (Nat.zero_le _)
    | inv a =>
      rw [e, Equation] at he
      rw [e, Row.earlier] at hp
      refine ⟨he.1, fun k hk => ?_⟩
      exact (grid_recip he (parent a hp).2 hk).mono (Nat.mul_le_mul_left _ (Nat.le_succ i))
    | avg a b =>
      rw [e, Equation] at he
      rw [e, Row.earlier] at hp
      have ha := parent a hp.1
      have hb := parent b hp.2
      have hz : c i 0 = 1 := by
        rw [he 0 (Nat.zero_le _), blend, mix, ha.1, hb.1]
        grind
      refine ⟨hz, ?_⟩
      intro k hk
      cases k with
      | zero => rw [hz]; exact grid_one _
      | succ k =>
        have w : Grid ((k+1)*B) (q i) := (hq i hi a b e).mono (by
          rw [Nat.succ_mul]
          exact Nat.le_add_left _ _)
        rw [he _ hk, blend, mix, Nat.mul_succ _ i, Nat.add_comm _ ((k+1)*B)]
        exact (w.mul (ha.2 _ hk)).add (((grid_one _).sub w).mul (hb.2 _ hk))

/-- Row i has one-based index i+1. The bound applies to any table satisfying the rows. -/
theorem coeff_grid (ht : Topo m g) (hq : Quantized B m g q) (hc : Rows B m g q c)
    (hi : i < m) (hk : k ≤ B) : Grid (k*B*(i+1)) (c i k) :=
  (grid_row ht hq hc hi).2 k hk

#print axioms grid_iff
#print axioms grid_zero
#print axioms grid_one
#print axioms Grid.mono
#print axioms Grid.add
#print axioms Grid.neg
#print axioms Grid.sub
#print axioms Grid.mul
#print axioms grid_rs
#print axioms coeff_grid

end CCV.Series
