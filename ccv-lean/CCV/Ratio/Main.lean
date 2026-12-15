import CCV.Ratio.Coherence
import CCV.Ratio.Bounds

namespace CCV.Ratio

variable {B m i : Nat} {g : Nat → Row} {q : Seq}

/-- The two tables need satisfy only their finite row equations. -/
theorem stable_equations {c : Nat → Seq} {s : Seq} (ht : Topo m g) (hq : Weights m g q)
    (hc : ∀ j, j < m → Equation B c j (q j) (g j))
    (hs : ∀ j, j < m → s j = Row.eval (9/8) (8/9) (fun a => 1/a) mix (q j) s (g j))
    (hi : i < m) : Stable B (c i) (s i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have htop := ht i hi
    have he := hc i hi
    rw [hs i hi]
    cases e : g i with
    | plus =>
      rw [e] at he
      exact (stable_plus B).congr he
    | minus =>
      rw [e] at he
      exact (stable_minus B).congr he
    | inv a =>
      rw [e] at htop he
      exact (ih a htop (Nat.lt_trans htop hi)).inv he
    | avg a b =>
      rw [e] at htop he
      have ha := ih a htop.1 (Nat.lt_trans htop.1 hi)
      have hb := ih b htop.2 (Nat.lt_trans htop.2 hi)
      obtain ⟨h0, h1⟩ := hq i hi a b e
      exact (ha.avg hb h0 h1).congr he

theorem stable_rows (ht : Topo m g) (hq : Weights m g q) (hi : i < m) :
    Stable B (coeffs B m g q i) (scale m g q i) :=
  stable_equations ht hq (fun _ hj => coeffs_spec ht hj) (fun _ hj => scale_spec ht hj) hi

theorem row_squares (ht : Topo m g) (hq : Weights m g q) (hi : i < m) :
    let c := coeffs B m g q i
    2 * rs B (fun k => scaled c (k+1) ^ 2) +
      2 * ((4 : Rat)^B * (scale m g q i - poly B c)) ^ 2 ≤ 1 := by
  have h := stable_rows (B := B) ht hq hi
  exact extract_squares h.constant (h.energy e0)

structure Estimate (B : Nat) (c : Seq) (s : Rat) : Prop where
  lo : 8/9 ≤ s
  hi : s ≤ 9/8
  lower : -(1/4 : Rat)^B ≤ poly B c - s
  upper : poly B c - s ≤ (1/4 : Rat)^B
  constant : c 0 = 1
  bound : ∀ k, k ≤ B → -(2 : Rat)^k ≤ c k ∧ c k ≤ (2 : Rat)^k

theorem Stable.estimate {c : Seq} {s : Rat} (h : Stable B c s) : Estimate B c s := by
  obtain ⟨hb, hl, hu⟩ := extract_bounds h.constant (h.energy e0)
  exact ⟨h.lo, h.hi, hl, hu, h.constant, hb⟩

theorem uniform_rows (ht : Topo m g) (hq : Weights m g q) (hi : i < m) :
    Estimate B (coeffs B m g q i) (scale m g q i) :=
  (stable_rows ht hq hi).estimate

/-- No relationship between weight tables of different rounds is needed. -/
theorem uniform_series {weights : Nat → Seq} (ht : Topo m g)
    (hw : ∀ j, Weights m g (weights j)) (j : Nat) (hi : i < m) :
    Estimate B (coeffs B m g (weights j) i) (scale m g (weights j) i) :=
  uniform_rows ht (hw j) hi

def rounded (B : Nat) (θ : Seq) : Seq := fun i =>
  let τ := 1 / (2 : Rat)^B
  τ * ((θ i / τ).floor : Rat)

theorem rounded_weights (B : Nat) {θ : Seq} (hθ : Weights m g θ) :
    Weights m g (rounded B θ) := by
  intro v hv a b e
  obtain ⟨hl, hu⟩ := hθ v hv a b e
  let τ := 1 / (2 : Rat)^B
  have ht : 0 < τ := by
    change 0 < 1 / (2 : Rat)^B
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.inv_pos.mpr (Rat.pow_pos (by decide))
  constructor
  · apply Rat.mul_nonneg (Rat.le_of_lt ht)
    apply Rat.intCast_nonneg.mpr
    apply Rat.le_floor_iff.mpr
    exact Rat.mul_nonneg hl (Rat.le_of_lt (Rat.inv_pos.mpr ht))
  · have h := Rat.mul_le_mul_of_nonneg_left (Rat.floor_le (θ v / τ)) (Rat.le_of_lt ht)
    rw [Rat.mul_comm τ (θ v / τ), Rat.div_mul_cancel (Rat.ne_of_gt ht)] at h
    exact Rat.le_trans h hu

theorem uniform_rounded {θ : Nat → Seq} (ht : Topo m g) (hw : ∀ j, Weights m g (θ j))
    (j : Nat) (hi : i < m) :
    Estimate B (coeffs B m g (rounded B (θ j)) i) (scale m g (rounded B (θ j)) i) :=
  uniform_series (weights := fun n => rounded B (θ n)) ht
    (fun n => rounded_weights B (hw n)) j hi

/-- The polynomial outputs depend on weights only. Proof values are witnesses. -/
theorem pointwise (B : Nat) (ht : Topo m g) (q : Seq)
    (hq : ∀ v, v < m → 0 ≤ q v ∧ q v ≤ 1) :
    ∃ s : Seq, ∀ v, v < m →
      s v = Row.eval (9/8) (8/9) (fun a => 1/a) mix (q v) s (g v) ∧
      Estimate B (coeffs B m g q v) (s v) := by
  have hw : Weights m g q := fun i hi _ _ _ => hq i hi
  exact ⟨scale m g q, fun _ hv => ⟨scale_spec ht hv, uniform_rows ht hw hv⟩⟩

#print axioms stable_equations
#print axioms stable_rows
#print axioms row_squares
#print axioms uniform_rows
#print axioms uniform_series
#print axioms uniform_rounded
#print axioms pointwise

end CCV.Ratio
