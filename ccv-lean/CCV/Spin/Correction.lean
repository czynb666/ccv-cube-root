import CCV.Spin.Mixed

namespace CCV.Spin.Mixed

open CCV.Ball CCV.Lift.Mixed CCV.Model

variable {n : Nat} {V : Type} [Space V] (R : Rep n V) {r : Rat}

def rawUnit : Form n → Mat n
  | .neg | .splitP _ => scalar 1
  | .meet => scalar (1+1)⁻¹
  | .join => scalar (1+1)
  | .dual => scalar (Four.sigma n)
  | .splitQ _ => scalar (Four.sigma n)⁻¹
  | .pack i j => add (P i) (P j)

theorem raw_unit (hn : 2 ≤ n) (f : Form n) :
    (ops R).raw f (ops R).I (ops R).I = rawUnit f := by
  cases f with
  | neg => exact inv_one
  | dual =>
    rw [Ops.raw, sigma_eq R hn]
    change scl (Four.sigma n) (hat (inv (scalar 1))) = scalar (Four.sigma n)
    rw [inv_one, hat_scalar, scl_scalar, Rat.mul_one]
  | meet =>
    change inv (add (inv (scalar 1)) (inv (scalar 1))) = scalar (n := n) (1+1)⁻¹
    rw [inv_one, add_scalar, inv_scalar]
  | join => exact add_scalar ..
  | pack i j =>
    change add (scl 1 (P i)) (scl 1 (P j)) = add (P i) (P j)
    rw [scl_one, scl_one]
  | splitP i =>
    change inv (scalar (ellP i (inv (scalar 1)))) = scalar (n := n) 1
    rw [inv_one, ellP_scalar, inv_one]
  | splitQ i =>
    rw [Ops.raw, sigma_eq R hn]
    change scl (inv (scalar (n := n) (Four.sigma n))).a (scalar (ellQ i (scalar 1))) =
      scalar (n := n) (Four.sigma n)⁻¹
    rw [inv_scalar, ellQ_scalar, scl_scalar, Rat.mul_one]; rfl

theorem raw_cases (hn : 2 ≤ n) (f : Form n) :
    (∃ t : Rat, 0 < t ∧ rawUnit f = scalar t) ∨ ∃ i j, f = .pack i j := by
  have hp := Four.sigma_pos hn
  cases f with
  | neg | splitP _ => exact .inl ⟨1, by decide, rfl⟩
  | dual => exact .inl ⟨_, hp, rfl⟩
  | meet => exact .inl ⟨_, Rat.inv_pos.mpr (by decide +kernel : (0 : Rat) < 1+1), rfl⟩
  | join => exact .inl ⟨1+1, by decide +kernel, rfl⟩
  | splitQ _ => exact .inl ⟨_, Rat.inv_pos.mpr hp, rfl⟩
  | pack i j => exact .inr ⟨i, j, rfl⟩

theorem projector_psd {S : Mat n} (hp : jordan S S = S) : PSD (R.op S) := by
  intro u
  have he := R.q_jordan S S u
  rw [hp] at he
  rw [he]; exact ip_nonneg _

theorem raw_nonneg (hn : 2 ≤ n) (f : Form n) : R.LE (scalar 0) (rawUnit f) := by
  rcases raw_cases hn f with ⟨t, ht, he⟩ | ⟨i, j, rfl⟩
  · rw [he]; exact R.pd_nonneg (R.scalar_pd ht)
  · apply R.zero_le_iff.mpr
    intro u
    rw [rawUnit, R.q_add]
    have := projector_psd R (P_sq hn i) u
    have := projector_psd R (P_sq hn j) u
    grind

def corrector (B : Mat n) := sub (scalar 1) (inv (add B (scalar 1)))

theorem lc_eq (hn : 2 ≤ n) (f : Form n) : (ops R).lc f = corrector (rawUnit f) := by
  rw [Ops.lc, raw_unit R hn]; rfl

theorem corrector_range {B : Mat n} (hb : R.LE (scalar 0) B) :
    R.LE (scalar 0) (corrector B) ∧ R.LE (corrector B) (scalar 1) := by
  have hp := R.scalar_pd (r := 1) (by decide)
  have he : R.LE (scalar 1) (add B (scalar 1)) := by
    intro u
    rw [R.q_add]
    have := R.zero_le_iff.mp hb u
    grind
  have hk : R.PD (add B (scalar 1)) := by
    intro u hu; have := hp u hu; have := he u; grind
  have hi := R.inv_antitone hp hk he
  rw [inv_one] at hi
  constructor <;> intro u <;> rw [corrector, R.q_sub]
  · rw [R.q_scalar 0]; have := hi u; grind
  · have := R.pd_psd (R.inv_pd hk) u; grind

theorem lc_range (hn : 2 ≤ n) (hr : 0 < r) (f : Form n) :
    let a := (ops R).inv (scalar r)
    let b := (ops R).scale a ((ops R).lc f)
    (ops R).le ((ops R).num 0) b ∧ (ops R).le b a := by
  change R.LE (scalar 0) (scl (inv (scalar (n := n) r)).a ((ops R).lc f)) ∧
    R.LE (scl (inv (scalar (n := n) r)).a ((ops R).lc f)) (inv (scalar r))
  rw [lc_eq R hn, inv_scalar]
  change R.LE (scalar 0) (scl r⁻¹ (corrector (rawUnit f))) ∧
    R.LE (scl r⁻¹ (corrector (rawUnit f))) (scalar r⁻¹)
  obtain ⟨lo, hi⟩ := corrector_range R (raw_nonneg R hn f)
  have hp := Rat.le_of_lt (Rat.inv_pos.mpr hr)
  constructor
  · simpa only [scl_scalar, Rat.mul_zero] using R.scl_mono hp lo
  · simpa only [scl_scalar, Rat.mul_one] using R.scl_mono hp hi

theorem lc_bit (hn : 2 ≤ n) (hr : 0 < r) {f : Form n} {b : Bool} (h : f.Fits (.bit b)) :
    (ops R).positive ((ops R).scale ((ops R).inv (scalar r)) ((ops R).lc f)) := by
  rcases raw_cases hn f with ⟨t, ht, he⟩ | ⟨i, j, rfl⟩
  · have hc : 0 < 1 - (t+1)⁻¹ := by
      have ht' : 0 < t+1 := by grind
      apply (Rat.mul_lt_mul_right ht').mp
      have := Rat.mul_inv_cancel _ (Rat.ne_of_gt ht')
      grind
    rw [lc_eq R hn, he, corrector, add_scalar, inv_scalar, sub_scalar]
    change (ops R).positive (scl (inv (scalar (n := n) r)).a (scalar (1 - (t+1)⁻¹)))
    rw [inv_scalar, scl_scalar]
    exact pos_scalar R (Rat.mul_pos (Rat.inv_pos.mpr hr) hc)
  · exact False.elim h

theorem order_laws (hn : 2 ≤ n) (hr : 0 < r) : OrderLaws (ops R) (scalar r) where
  refl := R.le_refl
  trans := R.le_trans
  add_mono := R.add_mono
  add_zero := add_zero
  scale_add _ := scl_add _
  inv_pos := inv_pos R
  add_pos := add_pos R
  inv_pd h := (pd_iff R hn).mpr (R.inv_pd ((pd_iff R hn).mp h))
  inv_inv h := inv_inv (Rat.ne_of_gt (R.det_pos ((pd_iff R hn).mp h)))
  reverse ha hb := R.inv_antitone ((pd_iff R hn).mp ha) ((pd_iff R hn).mp hb)
  add_nonneg ha hb := (pd_iff R hn).mpr (R.add_nonneg ((pd_iff R hn).mp ha) hb)
  pd_nonneg h := R.pd_nonneg ((pd_iff R hn).mp h)
  compress_add := compress_add
  compress_scale _ := compress_scl _
  compress_mono s _ _ h := R.compress_mono s h
  proj_pos := proj_pos R hn
  proj_neg := proj_neg R hn
  low_pd := (pd_iff R hn).mpr (R.inv_pd (R.scalar_pd hr))
  low_pos := inv_pos R (pos_scalar R hr)
  mult_pos := mult_pos R hn hr
  mult_cancel := mult_cancel R hn r
  lc_range := lc_range R hn hr
  lc_bit := lc_bit R hn hr

#print axioms raw_unit
#print axioms corrector_range
#print axioms lc_bit
#print axioms order_laws

end CCV.Spin.Mixed
