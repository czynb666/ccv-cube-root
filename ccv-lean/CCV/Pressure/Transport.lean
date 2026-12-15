import CCV.Pressure.Order

namespace CCV.Pressure

open Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
  [OrderedRing K] {R x y u v t c : K}

private theorem frac_le (hy : 0 < y) (hv : 0 < v) : x / y ≤ u / v ↔ x * v ≤ y * u := by
  rw [div_le hy, CommRing.mul_comm (u / v), Field.mul_div, le_div hv]

private theorem sum_valid (hx : Valid R x) (hy : Valid R y) : Valid (2 * R) (x + y) := by
  unfold Valid at *
  grind

private theorem raw_pos (hx : 0 < x) (hy : 0 < y) : 0 < x * y / (x + y) :=
  pos_div (pos_mul hx hy) (by grind)

private theorem raw_mono (hx : 0 < x) (hy : 0 < y) (hu : x ≤ u) (hv : y ≤ v) :
    x * y / (x + y) ≤ u * v / (u + v) := by
  rw [frac_le (by grind) (by grind)]
  have := mul_le_r hu (nn_mul (Std.le_of_lt hy) (show 0 ≤ v by grind))
  have := mul_le_r hv (nn_mul (Std.le_of_lt hx) (show 0 ≤ u by grind))
  grind

private theorem raw_bound (hx : 0 < x) (hy : 0 < y) (hxt : x ≤ t) (hyt : y ≤ t) :
    2 * (x * y / (x + y)) ≤ t := by
  rw [Field.mul_div, div_le (by grind)]
  have := mul_le_r hxt (Std.le_of_lt hy)
  have := mul_le_r hyt (Std.le_of_lt hx)
  grind

-- The scalar join is the same raw meet, on the sum and the cap 2R.
private theorem scalar_join_eq (h : 0 < R) (hx : 0 < x) (hy : 0 < y) :
    (scalar R).join x y = (x + y) * (2 * R) / (x + y + 2 * R) := by
  change (1 / (x + y) + 1 / (2 * R))⁻¹ = _
  have := pos_div (show (0 : K) < 1 by grind) (show 0 < x + y by grind)
  have := pos_div (show (0 : K) < 1 by grind) (show 0 < 2 * R by grind)
  grind

theorem scalar_mono (h : 0 < R) (hx : 0 < x) (hy : 0 < y) (hu : x ≤ u) (hv : y ≤ v) :
    (scalar R).meet x y ≤ (scalar R).meet u v ∧ (scalar R).join x y ≤ (scalar R).join u v := by
  constructor
  · have := raw_mono hx hy hu hv
    simp only [scalar]
    grind
  · rw [scalar_join_eq h hx hy, scalar_join_eq h (by grind) (by grind)]
    exact raw_mono (by grind) (by grind) (by grind) (by grind)

private theorem corr_den (h : 0 < R) (hc : 0 < c) (hx : 0 < x) :
    1 < 1 + c * (x + 1 / R) / R := by
  have := pos_div (show (0 : K) < 1 by grind) h
  have := pos_div (pos_mul hc (show 0 < x + 1 / R by grind)) h
  grind

private theorem corr_mono (h : 0 < R) (hc : 0 < c) (hx : 0 < x) (hu : x ≤ u) :
    corr R c x ≤ corr R c u := by
  have := corr_den h hc hx
  have := corr_den h hc (show 0 < u by grind)
  unfold corr
  rw [frac_le (by grind) (by grind)]
  grind

theorem corrected_mono (h : 0 < R) (hx : 0 < x) (hy : 0 < y) (hu : x ≤ u) (hv : y ≤ v) :
    (corrected R).meet x y ≤ (corrected R).meet u v ∧
    (corrected R).join x y ≤ (corrected R).join u v := by
  simp only [corrected]
  exact ⟨corr_mono h (pos_div (by grind) (by grind)) (raw_pos hx hy) (raw_mono hx hy hu hv),
    corr_mono h (pos_div (by grind) (by grind)) (by grind) (by grind)⟩

private theorem corr_bounds (h : 0 < R) (hc : 0 < c) (hx : 0 < x) :
    0 < corr R c x ∧ corr R c x ≤ x + 1 / R := by
  have hd := corr_den h hc hx
  have := pos_div (show (0 : K) < 1 by grind) h
  have hs : 0 < x + 1 / R := by grind
  unfold corr
  refine ⟨pos_div hs (by grind), (div_le (by grind)).mpr ?_⟩
  have := mul_le_l (Std.le_of_lt hd) (Std.le_of_lt hs)
  grind

private theorem corr_cap (h : 0 < R) (hc : 0 < c) (hx : 0 < x)
    (hcap : x + 1 / R ≤ R + c * (x + 1 / R)) : corr R c x ≤ R := by
  have := corr_den h hc hx
  unfold corr
  rw [div_le (by grind)]
  grind

private theorem raw_final (hx : Valid R x) (hy : Valid R y) (hl : x < 1 ∨ y < 1) :
    x * y / (x + y) ≤ 1 * R / (1 + R) := by
  rcases hl with h | h
  · exact raw_mono hx.1 hy.1 (Std.le_of_lt h) hy.2
  · rw [CommRing.mul_comm x y, Semiring.add_comm x y]
    exact raw_mono hy.1 hx.1 (Std.le_of_lt h) hx.2

private theorem gap_lt (ht : 0 < t) (hp : 0 < t * (y - x)) : x < y := by
  by_cases he : y ≤ x
  · have := mul_le_l he (Std.le_of_lt ht)
    grind
  grind

private theorem scalar_end (h : 1 < R) : (scalar R).meet 1 R < 1 := by
  change 1 * R / (1 + R) + 1 / (2 * R) < 1
  apply gap_lt (show 0 < 1 + R by grind)
  rw [show (1 + R) * (1 - (1 * R / (1 + R) + 1 / (2 * R))) = (R - 1) / (2 * R) by grind]
  exact pos_div (by grind) (by grind)

private theorem corrected_end (h : 1 < R) : (corrected R).meet 1 R < 1 := by
  let V := 1 * R / (1 + R) + 1 / R
  have hd : 1 < 1 + 1 / 3 * V / R :=
    corr_den (by grind) (pos_div (by grind) (by grind)) (raw_pos (by grind) (by grind))
  change V / (1 + 1 / 3 * V / R) < 1
  rw [div_lt (by grind), Semiring.one_mul]
  apply gap_lt (show 0 < 3 * (1 + R) by grind)
  rw [show (3 * (1 + R)) * ((1 + 1 / 3 * V / R) - V) =
    (1 - 1 / R) * (1 - 1 / R) by unfold V; grind]
  have hi : 1 / R < 1 := (div_lt (by grind)).mpr (by grind)
  exact pos_mul (by grind) (by grind)

theorem scalar_transport (h : 1 < R) : Transport R (scalar R) := by
  have hr : 0 < R := by grind
  have hi := pos_div (show (0 : K) < 1 by grind) hr
  have hi' : 1 / R < 1 := (div_lt hr).mpr (by grind)
  have hh : 2 * (1 / (2 * R)) = 1 / R := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    have := raw_pos hx.1 hy.1
    have := raw_bound hx.1 hy.1 hx.2 hy.2
    simp only [Valid, scalar]
    grind
  · intro x y hx hy
    rw [scalar_join_eq hr hx.1 hy.1]
    obtain ⟨hs, hcap⟩ := sum_valid hx hy
    have hd : 0 < 2 * R := by grind
    have := raw_bound hs hd hcap (by grind)
    exact ⟨raw_pos hs hd, by grind⟩
  · intro x y t hx hy hxt hyt
    have := raw_bound hx.1 hy.1 hxt hyt
    simp only [scalar]
    grind
  · intro x y hx hy
    rw [scalar_join_eq hr hx.1 hy.1]
    have hs := (sum_valid hx hy).1
    have := pos_mul hs hs
    have hle : (x + y) * (2 * R) / (x + y + 2 * R) ≤ x + y := by
      rw [div_le (by grind)]
      grind
    grind
  · intro x y hx hy hl
    apply Std.lt_of_le_of_lt _ (scalar_end h)
    have := raw_final hx hy hl
    simp only [scalar]
    grind

theorem corrected_transport (h : 1 < R) : Transport R (corrected R) := by
  have hr : 0 < R := by grind
  have hi : 1 / R < 1 := (div_lt hr).mpr (by grind)
  have h1 : (0 : K) < 1 / 3 := pos_div (by grind) (by grind)
  have h2 : (0 : K) < 2 / 3 := pos_div (by grind) (by grind)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    have hp := raw_pos hx.1 hy.1
    have := raw_bound hx.1 hy.1 hx.2 hy.2
    exact ⟨(corr_bounds hr h1 hp).1, corr_cap hr h1 hp (by grind)⟩
  · intro x y hx hy
    obtain ⟨hs, hcap⟩ := sum_valid hx hy
    exact ⟨(corr_bounds hr h2 hs).1, corr_cap hr h2 hs (by grind)⟩
  · intro x y t hx hy hxt hyt
    have := (corr_bounds hr h1 (raw_pos hx.1 hy.1)).2
    have := raw_bound hx.1 hy.1 hxt hyt
    simp only [corrected]
    grind
  · intro x y hx hy
    exact (corr_bounds hr h2 (sum_valid hx hy).1).2
  · intro x y hx hy hl
    exact Std.lt_of_le_of_lt (corr_mono hr h1 (raw_pos hx.1 hy.1) (raw_final hx hy hl))
      (corrected_end h)

#print axioms scalar_mono
#print axioms corrected_mono
#print axioms scalar_transport
#print axioms corrected_transport

end CCV.Pressure
