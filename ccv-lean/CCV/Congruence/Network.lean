import CCV.Congruence.Normalize
import CCV.Congruence.Relative
import CCV.Congruence.Local
import CCV.Congruence.Compile

namespace CCV.Congruence

open CCV.Ball CCV.Spin CCV.Model CCV.Lift CCV.Lift.Mixed

variable {n i p : Nat} {x : Nat → Bool} {gs : List (Gate n)} {s : Store (Val n)}
    {r D : Rat} {V : Type} [Space V] {R : Rep n V} {X : Mat n}

/-- The row predicate specializes the mixed algebra itself, so a `pack`
    or `seed` is a single row, even when its individual summands are singular. -/
def RowForm (R : Rep n V) : Row (lang n) → Prop
  | .src _ | .un .inv _ => True
  | .un (.lin a) _ => Normalized R (fun A _ => (unitAlg R).un (.lin a) A)
  | .bin b _ _ => Normalized R ((unitAlg R).bin b)

theorem compiled_unit (R : Rep n V) (hn : 3 ≤ n) (h : run x gs = some s) :
    UnitRows R (net x gs).rows := unit_rows R (local_unit R hn) h

theorem compiled_linear (hn : 3 ≤ n) (h : run x gs = some s) {row : Row (lang n)}
    (hi : (net x gs).rows[i]? = some row) : RowOK row ∧ RowForm (tensorRep hn) row := by
  have ok := (compiled_unit (tensorRep hn) hn h i row hi).1
  refine ⟨ok, ?_⟩
  cases row with
  | src => trivial
  | un a j =>
    cases a with
    | inv => trivial
    | lin a => exact (concrete_linear hn).1 a ok
  | bin b j k => exact (concrete_linear hn).2 b ok

abbrev exactRow (hn : 3 ≤ n) (x : Nat → Bool) (gs : List (Gate n)) (r : Rat) :=
  value (tensorRep hn) r (net x gs).rows

theorem compiled_relative (hn : 3 ≤ n) (h : run x gs = some s)
    (hr : 1 ≤ r) (hi : i < (net x gs).rows.length) :
    Sandwich r⁻¹ ((tensorRep hn).op (exactRow hn x gs 1 i))
      ((tensorRep hn).op (exactRow hn x gs r i)) :=
  relative (concrete_linear hn) (wiring h).1 (compiled_unit _ hn h) hr hi

theorem compiled_bounds (hn : 3 ≤ n) (h : run x gs = some s)
    (hr : 1 ≤ r) (hi : i < (net x gs).rows.length) :
    let A := exactRow hn x gs r i
    read (alg (model hn) (scalar r)) (net x gs).rows i = some A ∧
      (tensorRep hn).PD A ∧ Lower (1/(4*r)) ((tensorRep hn).op A) ∧
      Upper (3*r) ((tensorRep hn).op A) := by
  have hb := rescale_bounds hr ((compiled_unit _ hn h).bound hi) (compiled_relative hn h hr hi)
  exact ⟨value_read _ r (wiring h).1 hi,
    (tensorRep hn).pd_of_lower (reciprocal_pos (by grind : 0 < 4*r)) hb.1, hb⟩

/-- At an archived port the reference is the identity, including for ports
    consumed later or copied by aliasing. -/
theorem port_bounds (hn : 3 ≤ n) (h : run x gs = some s) (hr : 1 ≤ r)
    {u : Val n} (hp : s.out p = some u) :
    ∃ i A, (net x gs).ports.out p = some i ∧ i < (net x gs).rows.length ∧
      read (alg (model hn) (scalar r)) (net x gs).rows i = some A ∧
      Lower (1/r) ((tensorRep hn).op A) ∧ Upper r ((tensorRep hn).op A) := by
  let T := tensorRep hn
  have loc := (unit_trace T (local_unit T hn) (run_iff_trace.mp h)).2 p
  obtain ⟨i, addr, hi, hx⟩ := loc.address hp
  rw [hp, Option.map_some] at hx
  have he : exactRow hn x gs 1 i = scalar 1 :=
    Option.some.inj ((value_read T 1 (wiring h).1 hi).symm.trans hx)
  have hc := compiled_relative hn h hr hi
  rw [he] at hc
  refine ⟨i, _, addr, hi, value_read T r (wiring h).1 hi, ?_, ?_⟩
  · intro v
    have hh := (hc v).1
    rw [T.q_scalar, Rat.one_mul] at hh
    rw [Rat.div_def, Rat.one_mul]; exact hh
  · intro v
    have hh := (hc v).2
    rw [T.q_scalar, Rat.one_mul, Rat.div_def, Rat.one_mul, Rat.inv_inv] at hh
    exact hh

structure Window (R : Rep n V) (D : Rat) (X : Mat n) : Prop where
  lower : Lower (1/D) (R.op X)
  upper : Upper D (R.op X)

theorem Window.pd (h : Window R D X) (hD : 0 < D) : R.PD X :=
  R.pd_of_lower (reciprocal_pos hD) h.lower

theorem Window.inverse (h : Window R D X) (hD : 0 < D) : Window R D (inv X) := by
  have he : R.LE X (scalar D) := by intro v; rw [R.q_scalar]; exact h.upper v
  have hlo := R.inv_antitone (h.pd hD) (R.scalar_pd hD) he
  rw [inv_scalar] at hlo
  refine ⟨?_, inverse_upper hD h.lower (R.inv_pair_of_pd (h.pd hD)).1⟩
  intro v
  rw [Rat.div_def, Rat.one_mul, ← R.q_scalar]; exact hlo v

theorem compiled_window (hn : 3 ≤ n) (h : run x gs = some s) (hr : 1 ≤ r)
    (hD : 4*r ≤ D) (hi : i < (net x gs).rows.length) :
    Window (tensorRep hn) D (exactRow hn x gs r i) := by
  obtain ⟨_, _, lo, up⟩ := compiled_bounds hn h hr hi
  have hd := Spin.Mixed.reciprocal_mono (tensorRep hn) (by grind : 0 < 4*r) (by grind) hD
  constructor <;> intro v
  · apply Rat.le_trans _ (lo v)
    rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
    exact Rat.mul_le_mul_of_nonneg_right hd (N_nonneg v)
  · exact Rat.le_trans (up v) (Rat.mul_le_mul_of_nonneg_right (by grind) (N_nonneg v))

#print axioms compiled_unit
#print axioms compiled_linear
#print axioms compiled_relative
#print axioms compiled_bounds
#print axioms port_bounds
#print axioms Window.inverse
#print axioms compiled_window

end CCV.Congruence
