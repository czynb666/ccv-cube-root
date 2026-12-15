import CCV.Congruence.LocalBounds

namespace CCV.Congruence

open CCV.Ball CCV.Spin CCV.Lift.Mixed

variable {n : Nat} {V : Type} [Space V] (R : Rep n V) {r : Rat}

/-- The output tag fixes this matrix once and for all. In particular, no
    bound on an evolving input to the gate is needed here. -/
theorem lc_bounds (hn : 3 ≤ n) (f : Form n) (hf : ∀ i j, f = .pack i j → i ≠ j) :
    Lower (1/5) (R.op ((ops R).lc f)) ∧ Upper (2/3) (R.op ((ops R).lc f)) := by
  let B := Spin.Mixed.rawUnit f
  have hn2 : 2 ≤ n := by omega
  obtain ⟨lo, hi⟩ := raw_bounds R hn f hf
  have hb : R.LE (scalar (5/4)) (add B (scalar 1)) := by
    intro u; rw [R.q_scalar, R.q_add, R.q_scalar]; have := lo u; unfold B; grind
  have ht : R.LE (add B (scalar 1)) (scalar 3) := by
    intro u; rw [R.q_add, R.q_scalar, R.q_scalar]; have := hi u; unfold B; grind
  have hp := R.scalar_pd (by decide +kernel : (0 : Rat) < 5/4)
  have hpd : R.PD (add B (scalar 1)) := by
    intro u hu; have := hp u hu; have := hb u; grind
  have h1 := R.inv_antitone hp hpd hb
  have h2 := R.inv_antitone hpd (R.scalar_pd (by decide)) ht
  rw [inv_scalar] at h1 h2
  rw [Spin.Mixed.lc_eq R hn2, Spin.Mixed.corrector]
  constructor <;> intro u <;> rw [R.q_sub, R.q_scalar]
  · have h := h1 u; rw [R.q_scalar] at h; unfold B at h; grind
  · have h := h2 u; rw [R.q_scalar] at h; unfold B at h; grind

/-- The local correction bound for a free positive raw input, before
    assuming it is the output of any compiled expression. -/
theorem corrected (hn : 3 ≤ n) (hr : 1 ≤ r) (f : Form n)
    (hf : ∀ i j, f = .pack i j → i ≠ j) {H : Mat n} (hp : R.PD H) :
    let Y := (ops R).correct (scalar r) f H
    R.PD Y ∧ Lower (1/(2*r)) (R.op Y) ∧ Upper (5*r) (R.op Y) ∧
      R.LE Y (add H (scalar r⁻¹)) ∧ R.LE (inv Y) (add (inv H) (scalar r⁻¹)) := by
  have h2 : 2 ≤ n := by omega
  have hpr : 0 < r := by grind
  have hi := Rat.inv_pos.mpr hpr
  have hnz := Rat.le_of_lt hi
  have hle : r⁻¹ ≤ r := Rat.le_trans (Spin.Mixed.reciprocal_mono R (by decide) hpr hr)
    (Rat.le_trans (by decide +kernel) hr)
  let B := add H (scalar r⁻¹)
  let Z := add (inv B) (scl r⁻¹ ((ops R).lc f))
  have hb := R.add_pd hp (R.scalar_pd hi)
  have hlow : R.LE (scalar r⁻¹) B := by
    intro u; unfold B; rw [R.q_add]; have := R.pd_psd hp u; grind
  have hiB := R.inv_antitone (R.scalar_pd hi) hb hlow
  rw [inv_scalar, Rat.inv_inv] at hiB
  have hzi : R.LE (scalar (1/(5*r))) Z := by
    intro u
    have h := Rat.mul_le_mul_of_nonneg_left ((lc_bounds R hn f hf).1 u) hnz
    have hz : 0 ≤ q (R.op (inv B)) u := R.pd_psd (R.inv_pd hb) u
    rw [R.q_scalar, R.q_add, R.q_scl, Rat.div_def, Rat.inv_mul_rev]
    rw [Rat.div_def] at h; grind
  have hzu : R.LE Z (scalar (2*r)) := by
    intro u
    have h := Rat.mul_le_mul_of_nonneg_left ((lc_bounds R hn f hf).2 u) hnz
    have hx := hiB u
    rw [R.q_scalar] at hx
    rw [R.q_add, R.q_scl, R.q_scalar]
    have := Rat.mul_le_mul_of_nonneg_right hle (N_nonneg u)
    have := Rat.mul_nonneg hnz (N_nonneg u)
    grind
  have h5 := reciprocal_pos (show 0 < 5*r by grind)
  have hz : R.PD Z := by
    intro u hu; have := R.scalar_pd h5 u hu; have := hzi u; grind
  have lo := R.inv_antitone hz (R.scalar_pd (by grind)) hzu
  have up := R.inv_antitone (R.scalar_pd h5) hz hzi
  rw [inv_scalar] at lo
  rw [inv_scalar, Rat.div_def, Rat.one_mul, Rat.inv_inv] at up
  have hy : (ops R).correct (scalar r) f H = inv Z := by
    change inv (add (inv (add H (inv (scalar r))))
      (scl (inv (scalar (n := n) r)).a ((ops R).lc f))) = inv Z
    rw [inv_scalar]; rfl
  have side := ((Spin.Mixed.order_laws R h2 hpr).correction f
    ((Spin.Mixed.pd_iff R h2).mpr hp)).2
  change R.LE ((ops R).correct (scalar r) f H) (add H (inv (scalar r))) ∧
    R.LE (inv ((ops R).correct (scalar r) f H)) (add (inv H) (inv (scalar r))) at side
  rw [hy, inv_scalar] at side
  rw [hy]
  refine ⟨R.inv_pd hz, ?_, ?_, side⟩
  · intro u; rw [Rat.div_def, Rat.one_mul, ← R.q_scalar]; exact lo u
  · intro u; rw [← R.q_scalar]; exact up u

#print axioms lc_bounds
#print axioms corrected

end CCV.Congruence
