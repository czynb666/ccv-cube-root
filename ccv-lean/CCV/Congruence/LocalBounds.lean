import CCV.Congruence.Core

namespace CCV.Congruence

open CCV.Ball CCV.Spin CCV.Lift.Mixed

variable {n : Nat} {V : Type} [Space V] (R : Rep n V)
variable {A : Mat n} {l h : Rat}

private theorem from_order (lo : R.LE (scalar l) A) (hi : R.LE A (scalar h)) :
    Lower l (R.op A) ∧ Upper h (R.op A) := by
  constructor <;> intro u <;> rw [← R.q_scalar]
  · exact lo u
  · exact hi u

private theorem scalar_bounds {t : Rat} (lo : l ≤ t) (hi : t ≤ h) :
    Lower l (R.op (scalar t)) ∧ Upper h (R.op (scalar t)) :=
  from_order R ((Spin.Mixed.scalar_le R).mpr lo) ((Spin.Mixed.scalar_le R).mpr hi)

private theorem widen {a b : Rat} (p : Lower l (R.op A) ∧ Upper h (R.op A))
    (lo : a ≤ l) (hi : h ≤ b) : Lower a (R.op A) ∧ Upper b (R.op A) :=
  ⟨fun u => Rat.le_trans (Rat.mul_le_mul_of_nonneg_right lo (N_nonneg u)) (p.1 u),
   fun u => Rat.le_trans (p.2 u) (Rat.mul_le_mul_of_nonneg_right hi (N_nonneg u))⟩

theorem raw_bounds (hn : 3 ≤ n) (f : Form n) (hf : ∀ i j, f = .pack i j → i ≠ j) :
    Lower (1/4) (R.op (Spin.Mixed.rawUnit f)) ∧ Upper 2 (R.op (Spin.Mixed.rawUnit f)) := by
  have hn2 : 2 ≤ n := by omega
  cases f with
  | neg | meet | join | splitP _ =>
    rw [Spin.Mixed.rawUnit]
    apply scalar_bounds R <;> decide +kernel
  | dual =>
    rw [Spin.Mixed.rawUnit]
    exact scalar_bounds R (Rat.le_trans (by decide +kernel) (Rat.le_of_lt (half_lt_sigma hn2)))
      (Rat.le_trans (Four.sigma_le_one hn2) (by decide))
  | splitQ _ =>
    rw [Spin.Mixed.rawUnit]
    apply scalar_bounds R
    · have h := Spin.Mixed.reciprocal_mono R (Four.sigma_pos hn2) (by decide)
        (Four.sigma_le_one hn2)
      exact Rat.le_trans (by decide +kernel) h
    · simpa only [Rat.div_def, Rat.one_mul] using Four.inv_sigma_le_two hn2
  | pack i j =>
    exact widen R (R.pack_bounds hn2 (hf i j rfl)) Rat.le_refl (by decide +kernel)

theorem UnitBound.one : UnitBound R (scalar 1) :=
  scalar_bounds R (by decide +kernel) (by decide)

theorem UnitBound.of_raw (p : Lower (1/4) (R.op A) ∧ Upper 2 (R.op A)) : UnitBound R A :=
  widen R p Rat.le_refl (by decide)

/-- The two varying nodes between the raw output and the fixed correction row. -/
theorem UnitBound.shift_inv (p : Lower (1/4) (R.op A) ∧ Upper 2 (R.op A)) :
    UnitBound R (add A (scalar 1)) ∧ UnitBound R (inv (add A (scalar 1))) := by
  have lo : R.LE (scalar (5/4)) (add A (scalar 1)) := by
    intro u
    rw [R.q_scalar, R.q_add, R.q_scalar]
    have := p.1 u
    grind
  have hi : R.LE (add A (scalar 1)) (scalar 3) := by
    intro u
    rw [R.q_add, R.q_scalar, R.q_scalar]
    have := p.2 u
    grind
  have hl := R.scalar_pd (by decide +kernel : (0 : Rat) < 5/4)
  have hp : R.PD (add A (scalar 1)) := by
    intro u hu
    have := hl u hu
    have := lo u
    grind
  have il := R.inv_antitone hp (R.scalar_pd (by decide)) hi
  have ih := R.inv_antitone hl hp lo
  rw [inv_scalar] at il ih
  exact ⟨widen R (from_order R lo hi) (by decide +kernel) Rat.le_refl,
    widen R (from_order R il ih) (by decide +kernel) (by decide +kernel)⟩

#print axioms raw_bounds
#print axioms UnitBound.shift_inv

end CCV.Congruence
