import CCV.Four.Base

namespace CCV.Four

variable {n : Nat} {w v : Fin n → Rat}

private theorem add_square (x y : Rat) :
    (x + y) * (x + y) = x * x + y * y + 2 * (x * y) := by grind

/-- Polarization of the cone determinant, without positivity hypotheses. -/
theorem delta_plus_expansion (w v : Fin n → Rat) :
    delta (plus w v) = delta w + delta v +
      (mass w * mass v - sum (fun i => w i * v i)) := by
  unfold delta
  rw [mass_plus]
  simp only [plus, add_square, sum_add, sum_mul]
  grind

private theorem dot_scales (x y : Rat) (w v : Fin n → Rat) :
    sum (fun i => scale x w i * scale y v i) = x * y * sum (fun i => w i * v i) := by
  have e : (fun i => scale x w i * scale y v i) =
      (fun i => x * y * (w i * v i)) := by
    funext i
    unfold scale
    grind
  rw [e, sum_mul]

theorem delta_scale (x : Rat) (w : Fin n → Rat) :
    delta (scale x w) = x * x * delta w := by
  unfold delta
  rw [mass_scale, dot_scales]
  grind

theorem delta_plus_scales (x y : Rat) (w v : Fin n → Rat) :
    delta (plus (scale x w) (scale y v)) =
      x * x * delta w + y * y * delta v +
      x * y * (mass w * mass v - sum (fun i => w i * v i)) := by
  rw [delta_plus_expansion, delta_scale, delta_scale, mass_scale, mass_scale, dot_scales]
  grind

private theorem dot_spike (w : Fin n → Rat) (i : Fin n) (x : Rat) :
    sum (fun j => w j * spike i x j) = w i * x := by
  have e : (fun j => w j * spike i x j) = spike i (w i * x) := by
    funext j
    by_cases h : j = i <;> simp [spike, h]
  rw [e, sum_spike]

theorem delta_plus_spike_eq (w : Fin n → Rat) (i : Fin n) (x : Rat) :
    delta (plus w (spike i x)) = delta w + x * r w i := by
  have hs : delta (spike i x) = 0 := by
    rw [delta, dot_spike, mass_spike, spike, ite_eq_left rfl]
    grind
  rw [delta_plus_expansion, hs, mass_spike, dot_spike, r]
  grind

theorem delta_plus_lower (hw : Full w) (hv : Full v) :
    delta w + delta v ≤ delta (plus w v) := by
  have h : sum (fun i => w i * v i) ≤ mass w * mass v := by
    calc
      _ ≤ sum (fun i => mass w * v i) := sum_mono fun i =>
        Rat.mul_le_mul_of_nonneg_right (le_mass hw.nonneg i) (hv.nonneg i)
      _ = _ := sum_mul (mass w) v
  rw [delta_plus_expansion]
  grind

theorem delta_plus_upper (hw : Full w) (hv : Full v) :
    delta (plus w v) ≤ delta w + delta v + mass w * mass v := by
  have h : 0 ≤ sum (fun i => w i * v i) :=
    sum_nonneg fun i => Rat.mul_nonneg (hw.nonneg i) (hv.nonneg i)
  rw [delta_plus_expansion]
  grind

theorem Full.plus (hw : Full w) (hv : Full v) : Full (plus w v) := by
  constructor
  · intro i
    have h := hw.nonneg i
    have k := hv.nonneg i
    change 0 ≤ w i + v i
    grind
  · have h := delta_plus_lower hw hv
    have p := hw.delta_pos
    have q := hv.delta_pos
    grind

#print axioms delta_plus_expansion
#print axioms delta_scale
#print axioms delta_plus_scales
#print axioms delta_plus_spike_eq
#print axioms delta_plus_lower
#print axioms delta_plus_upper
#print axioms Full.plus

end CCV.Four
