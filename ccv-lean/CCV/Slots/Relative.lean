import CCV.Slots.Stage

namespace CCV.Slots

open CCV.Ball CCV.Spin CCV.Lift

theorem Kraus.transfer {n : Nat} {V : Type} [Space V] {R : Rep n V}
    {f : Mat n → Mat n → Mat n} {A B X Y : Mat n} {l : Rat} (h : Kraus R f)
    (ha : Sandwich l (R.op A) (R.op X)) (hb : Sandwich l (R.op B) (R.op Y)) :
    Sandwich l (R.op (f A B)) (R.op (f X Y)) := by
  obtain ⟨is, hi⟩ := h
  rw [hi, hi]
  apply Sandwich.weightedRow (W := fun _ => V) Term.c (fun i _ => i.nonneg)
  intro i _; unfold Term.pick; split <;> assumption

namespace Mix

variable {n : Nat} {hn : 3 ≤ n} {rs : List (Node n)} {r D : Rat}

theorem relative (ht : Topo rs) (hv : Legal rs) (hx : Spectra hn 1 rs 4) (hr : 1 ≤ r)
    {i : Nat} (hi : i < rs.length) :
    Sandwich (1/r) ((rep hn).op (exactAt hn 1 rs i)) ((rep hn).op (exactAt hn r rs i)) := by
  have hp : 0 < r := by grind
  have hl := reciprocal_pos hp
  have he : 1/(1/r) = r := by rw [Rat.div_def, Rat.one_mul, Rat.div_def, Rat.one_mul, Rat.inv_inv]
  have hle : 1/r ≤ r := by
    apply Rat.le_trans _ hr
    apply Rat.le_of_mul_le_mul_right _ hp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hp), Rat.one_mul]; exact hr
  apply ht.row_induction (P := fun k => Sandwich (1/r) ((rep hn).op (exactAt hn 1 rs k))
    ((rep hn).op (exactAt hn r rs k))) hi
  intro k q hq ih
  have valid := hv k q hq
  rw [exact_eq hn 1 ht hq, exact_eq hn r ht hq]
  cases q with
  | src o =>
    cases o <;> intro u <;> rw [point, point, (rep hn).q_scalar, (rep hn).q_scalar, he]
    · rw [Rat.one_mul]; exact ⟨Rat.mul_le_mul_of_nonneg_right hle (N_nonneg u), Rat.le_refl⟩
    · rw [show (1 : Rat)⁻¹ = 1 by decide +kernel, Rat.one_mul, Rat.div_def, Rat.one_mul]
      rw [Rat.div_def, Rat.one_mul] at hle
      exact ⟨Rat.le_refl, Rat.mul_le_mul_of_nonneg_right hle (N_nonneg u)⟩
  | un o j =>
    have hj : j ∈ (Row.un (l := Lift.Mixed.lang n) o j).refs := by simp [Row.refs]
    have hh := ih j hj
    cases o with
    | lin o => exact (linear_kraus hn o valid).transfer hh hh
    | inv =>
      have hjk := ht k _ hq j hj
      have hjr := Nat.lt_trans hjk (List.getElem?_eq_some_iff.mp hq).1
      have h1 := (rep hn).pd_of_lower (by decide +kernel : (0 : Rat) < 1/4) (hx j hjr).1
      have h2 : (rep hn).PD (exactAt hn r rs j) := by
        intro u hu; have := Rat.mul_pos hl (h1 u hu); have := (hh u).1; grind
      exact sandwich_inverse hl ((rep hn).op_sa _) ((rep hn).pd_psd h1) ((rep hn).op_sa _)
        ((rep hn).inv_pair_of_pd h1).1 ((rep hn).inv_pair_of_pd h2).1 hh
  | bin o i j =>
    exact (binary_kraus hn o).transfer (ih i (by simp [Row.refs])) (ih j (by simp [Row.refs]))

theorem spectra_of_unit (ht : Topo rs) (hv : Legal rs) (hx : Spectra hn 1 rs 4) (hr : 1 ≤ r)
    (hcap : 4*r ≤ D) : Spectra hn r rs D := by
  have hp : 0 < r := by grind
  have hD : 0 < D := by grind
  have hc : 1/D ≤ (1/r)*(1/4) := by
    have e := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt hp)
    apply Rat.le_of_mul_le_mul_right _ hD
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hD)]
    have := Rat.mul_le_mul_of_nonneg_left hcap (Rat.le_of_lt (reciprocal_pos hp))
    grind
  intro i hi
  have h := relative ht hv hx hr hi
  constructor <;> intro u
  · have h1 := Rat.mul_le_mul_of_nonneg_right hc (N_nonneg u)
    rw [Rat.mul_assoc] at h1
    exact Rat.le_trans h1 (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left ((hx i hi).1 u)
      (Rat.le_of_lt (reciprocal_pos hp))) (h u).1)
  · have h1 := (h u).2
    rw [Rat.div_def, Rat.one_mul, Rat.div_def, Rat.one_mul, Rat.inv_inv] at h1
    have := Rat.mul_le_mul_of_nonneg_left ((hx i hi).2 u) (Rat.le_of_lt hp)
    have := Rat.mul_le_mul_of_nonneg_right hcap (N_nonneg u)
    grind

def scale (i : Nat) : Rat := (9/8)^i

theorem scale_succ (i : Nat) : scale (i+1) = scale i * (9/8) := Rat.pow_succ _ _

theorem scale_bounds (i : Nat) : 1 ≤ scale i ∧ scale i ≤ 2^i := by
  induction i with
  | zero => rw [scale, Rat.pow_zero, Rat.pow_zero]; exact ⟨Rat.le_refl, Rat.le_refl⟩
  | succ i ih => rw [scale_succ, Rat.pow_succ]; grind

theorem spectra_at (ht : Topo rs) (hv : Legal rs) (hx : Spectra hn 1 rs 4)
    {i h : Nat} (hi : i ≤ h) : Spectra hn (scale i) rs (2^(h+2)) := by
  apply spectra_of_unit ht hv hx (scale_bounds i).1
  have he : (2 : Rat)^i ≤ 2^h := by
    simpa only [Rat.natCast_pow, Rat.natCast_ofNat] using
      Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
  have := (scale_bounds i).2
  rw [Rat.pow_succ, Rat.pow_succ]; grind

#print axioms Kraus.transfer
#print axioms relative
#print axioms spectra_of_unit
#print axioms spectra_at

end Mix
end CCV.Slots
