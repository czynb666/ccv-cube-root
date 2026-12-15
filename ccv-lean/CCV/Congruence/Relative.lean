import CCV.Congruence.Bridge

namespace CCV.Congruence

open CCV.Ball CCV.Spin CCV.Lift CCV.Lift.Mixed

variable {n : Nat} {V : Type} [Space V] {R : Rep n V} {r D : Rat}
    {rs : List (Row (lang n))} {i : Nat} {row : Row (lang n)}

/-- An addressable version of the existing forward sweep. The fallback is
    never used on in-range reads of a topological graph. -/
def value (R : Rep n V) (r : Rat) (rs : List (Row (lang n))) (i : Nat) : Mat n :=
  (read (alg (ops R) (scalar r)) rs i).getD (scalar 0)

theorem value_read (R : Rep n V) (r : Rat) (ht : Topo rs) (hi : i < rs.length) :
    read (alg (ops R) (scalar r)) rs i = some (value R r rs i) := by
  obtain ⟨_, hx⟩ := read_some (alg (ops R) (scalar r)) ht hi
  rw [value, hx]; rfl

theorem value_eq (R : Rep n V) (r : Rat) (ht : Topo rs) (hi : rs[i]? = some row) :
    row.eval (alg (ops R) (scalar r)) (fun j => some (value R r rs j)) =
      some (value R r rs i) := by
  have hb := (List.getElem?_eq_some_iff.mp hi).1
  rw [← value_read R r ht hb, read_eq _ ht hi]
  exact row.eval_congr _ fun j hj => (value_read R r ht (Nat.lt_trans (ht i _ hi j hj) hb)).symm

theorem UnitRows.bound (hu : UnitRows R rs) (hi : i < rs.length) :
    UnitBound R (value R 1 rs i) := by
  obtain ⟨_, ha, hb⟩ := (hu i _ (List.getElem?_eq_getElem hi)).2
  unfold unitAlg at ha
  rw [value, ha]; exact hb

theorem UnitRows.pd (hu : UnitRows R rs) (hi : i < rs.length) : R.PD (value R 1 rs i) :=
  R.pd_of_lower (by decide +kernel : (0 : Rat) < 1/4) (hu.bound hi).1

private theorem source_relative (R : Rep n V) (hr : 1 ≤ r) (a : Source) :
    Sandwich r⁻¹ (R.op ((unitAlg R).src a)) (R.op ((alg (ops R) (scalar r)).src a)) := by
  have h : r⁻¹ ≤ r := Rat.le_trans (Spin.Mixed.reciprocal_mono R
    (by decide : (0 : Rat) < 1) (by grind) hr) (Rat.le_trans (by decide +kernel) hr)
  intro u
  have hl := Rat.mul_le_mul_of_nonneg_right h (N_nonneg u)
  rw [Rat.div_def, Rat.one_mul, Rat.inv_inv]
  cases a with
  | high =>
    change r⁻¹ * q (R.op (scalar 1)) u ≤ q (R.op (scalar r)) u ∧
      q (R.op (scalar r)) u ≤ r * q (R.op (scalar 1)) u
    rw [R.q_scalar, R.q_scalar, Rat.one_mul]; exact ⟨hl, Rat.le_refl⟩
  | low =>
    change r⁻¹ * q (R.op (inv (scalar 1))) u ≤ q (R.op (inv (scalar r))) u ∧
      q (R.op (inv (scalar r))) u ≤ r * q (R.op (inv (scalar 1))) u
    rw [inv_one, inv_scalar, R.q_scalar, R.q_scalar, Rat.one_mul]; exact ⟨Rat.le_refl, hl⟩

private theorem pd_of_sandwich {A X : Mat n} {l : Rat} (hl : 0 < l) (ha : R.PD A)
    (h : Sandwich l (R.op A) (R.op X)) : R.PD X := by
  intro u hu
  have := Rat.mul_pos hl (ha u hu)
  have := (h u).1
  grind

/-- A single factor `r` for the whole graph. At an inverse row the
    lower comparison supplies invertibility of the new parent. -/
theorem relative (hl : LinearRows R) (ht : Topo rs) (hu : UnitRows R rs)
    (hr : 1 ≤ r) (hi : i < rs.length) :
    Sandwich r⁻¹ (R.op (value R 1 rs i)) (R.op (value R r rs i)) := by
  apply ht.row_induction (P := fun j =>
    Sandwich r⁻¹ (R.op (value R 1 rs j)) (R.op (value R r rs j))) hi
  intro k q hk ih
  have h1 := value_eq R 1 ht hk
  have h2 := value_eq R r ht hk
  have ok := (hu _ _ hk).1
  cases q with
  | src a =>
    rw [← Option.some.inj h1, ← Option.some.inj h2]
    exact source_relative R hr a
  | un a j =>
    have h := ih j (.head _)
    have hj := Nat.lt_trans (ht k _ hk j (.head _)) (List.getElem?_eq_some_iff.mp hk).1
    simp only [Row.eval, Option.map_some, Option.some.injEq] at h1 h2
    rw [← h1, ← h2]
    cases a with
    | inv =>
      have px := hu.pd hj
      have hp := Rat.inv_pos.mpr (show 0 < r by grind)
      have py := pd_of_sandwich hp px h
      exact sandwich_inverse hp (R.op_sa _) (R.pd_psd px) (R.op_sa _)
        (R.inv_pair_of_pd px).1 (R.inv_pair_of_pd py).1 h
    | lin a => exact (hl.1 a ok).sandwich h h
  | bin b j k' =>
    simp only [Row.eval, Option.bind_some, Option.map_some, Option.some.injEq] at h1 h2
    rw [← h1, ← h2]
    exact (hl.2 b ok).sandwich (ih j (.head _)) (ih k' (.tail _ (.head _)))

theorem rescale_bounds {A X : Mat n} (hr : 1 ≤ r) (hb : UnitBound R A)
    (hc : Sandwich r⁻¹ (R.op A) (R.op X)) :
    Lower (1/(4*r)) (R.op X) ∧ Upper (3*r) (R.op X) := by
  have hp : 0 < r := by grind
  constructor <;> intro u
  · have hh := Rat.mul_le_mul_of_nonneg_left (hb.1 u) (Rat.le_of_lt (Rat.inv_pos.mpr hp))
    apply Rat.le_trans _ (hc u).1
    simpa only [Rat.div_def, Rat.inv_mul_rev, Rat.one_mul, Rat.mul_assoc] using hh
  · have hh := Rat.mul_le_mul_of_nonneg_left (hb.2 u) (Rat.le_of_lt hp)
    apply Rat.le_trans (hc u).2
    rw [Rat.div_def, Rat.one_mul, Rat.inv_inv, Rat.mul_comm 3 r, Rat.mul_assoc]
    exact hh

#print axioms value_eq
#print axioms relative
#print axioms rescale_bounds

end CCV.Congruence
