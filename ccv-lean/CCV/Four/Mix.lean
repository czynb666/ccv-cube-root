import CCV.Four.MixQuad

namespace CCV.Four

variable {n : Nat} {w v : Fin n → Rat} {x : Rat}

/-- Span weights for two full supports. The intersection has weights `plus w v`. -/
def twoK (w v : Fin n → Rat) : Fin n → Rat :=
  scale (delta (plus w v))⁻¹ (plus (scale (delta v) w) (scale (delta w) v))

/-- Span weights for a full support and the atom of loss `x` at `i`. -/
def atomK (w : Fin n → Rat) (i : Fin n) (x : Rat) : Fin n → Rat :=
  scale (x + r w i)⁻¹ (plus (scale x w) (spike i (delta w)))

theorem twoK_apply (w v : Fin n → Rat) (i : Fin n) :
    twoK w v i = (delta v * w i + delta w * v i) / delta (plus w v) := by
  rw [Rat.div_def, Rat.mul_comm]
  rfl

theorem atomK_apply (w : Fin n → Rat) (i : Fin n) (x : Rat) (j : Fin n) :
    atomK w i x j = (x * w j + (if j = i then delta w else 0)) / (x + r w i) := by
  rw [Rat.div_def, Rat.mul_comm]
  rfl

theorem atomDen_pos (hw : Full w) (i : Fin n) (hx : 0 < x) : 0 < x + r w i := by
  have h := le_mass hw.nonneg i
  unfold r
  grind

private theorem mix_nonneg {a b t : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    0 ≤ (a + b) / t := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr ht))

theorem twoK_nonneg (hw : Full w) (hv : Full v) (i : Fin n) : 0 ≤ twoK w v i := by
  rw [twoK_apply]
  exact mix_nonneg (Rat.mul_nonneg (Rat.le_of_lt hv.delta_pos) (hw.nonneg i))
    (Rat.mul_nonneg (Rat.le_of_lt hw.delta_pos) (hv.nonneg i)) (hw.plus hv).delta_pos

theorem atomK_nonneg (hw : Full w) (i : Fin n) (hx : 0 < x) (j : Fin n) :
    0 ≤ atomK w i x j := by
  rw [atomK_apply]
  apply mix_nonneg (Rat.mul_nonneg (Rat.le_of_lt hx) (hw.nonneg j)) _ (atomDen_pos hw i hx)
  split
  · exact Rat.le_of_lt hw.delta_pos
  · exact Rat.le_refl

theorem delta_twoK_num (w v : Fin n → Rat) :
    delta (plus (scale (delta v) w) (scale (delta w) v)) =
      delta w * delta v * delta (plus w v) := by
  rw [delta_plus_scales, delta_plus_expansion]
  grind

theorem delta_atomK_num (w : Fin n → Rat) (i : Fin n) (x : Rat) :
    delta (plus (scale x w) (spike i (delta w))) = x * delta w * (x + r w i) := by
  rw [delta_plus_spike_eq, delta_scale, r_scale]
  grind

-- Both numerator determinants contain one copy of the normalizing denominator.
private theorem delta_normalized {u : Fin n → Rat} {p t : Rat} (ht : 0 < t)
    (h : delta u = p * t) : delta (scale t⁻¹ u) = p / t := by
  rw [delta_scale, h, Rat.div_def]
  calc
    _ = (t * t⁻¹) * (p * t⁻¹) := by grind
    _ = _ := by rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt ht), Rat.one_mul]

theorem delta_twoK (hw : Full w) (hv : Full v) :
    delta (twoK w v) = delta w * delta v / delta (plus w v) :=
  delta_normalized (hw.plus hv).delta_pos (delta_twoK_num w v)

theorem delta_atomK (hw : Full w) (i : Fin n) (hx : 0 < x) :
    delta (atomK w i x) = x * delta w / (x + r w i) :=
  delta_normalized (atomDen_pos hw i hx) (delta_atomK_num w i x)

theorem Full.twoK (hw : Full w) (hv : Full v) : Full (twoK w v) := by
  refine ⟨twoK_nonneg hw hv, ?_⟩
  rw [delta_twoK hw hv, Rat.div_def]
  exact Rat.mul_pos (Rat.mul_pos hw.delta_pos hv.delta_pos) (Rat.inv_pos.mpr (hw.plus hv).delta_pos)

theorem Full.atomK (hw : Full w) (i : Fin n) (hx : 0 < x) : Full (atomK w i x) := by
  refine ⟨atomK_nonneg hw i hx, ?_⟩
  rw [delta_atomK hw i hx, Rat.div_def]
  exact Rat.mul_pos (Rat.mul_pos hx hw.delta_pos) (Rat.inv_pos.mpr (atomDen_pos hw i hx))

theorem r_twoK (w v : Fin n → Rat) (i : Fin n) :
    r (twoK w v) i = (delta v * r w i + delta w * r v i) / delta (plus w v) := by
  rw [twoK, r_scale, r_plus, r_scale, r_scale, Rat.div_def, Rat.mul_comm]

theorem r_atomK (w : Fin n → Rat) (i : Fin n) (x : Rat) (j : Fin n) :
    r (atomK w i x) j = (x * r w j + (if j = i then 0 else delta w)) / (x + r w i) := by
  have h : r (spike i (delta w)) j = if j = i then 0 else delta w := by
    rw [r, mass_spike, spike]
    split <;> grind
  rw [atomK, r_scale, r_plus, r_scale, h, Rat.div_def, Rat.mul_comm]

theorem mul_delta_twoK (hw : Full w) (hv : Full v) :
    delta (plus w v) * delta (twoK w v) = delta w * delta v := by
  rw [delta_twoK hw hv, Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt (hw.plus hv).delta_pos)]

theorem mul_delta_atomK (hw : Full w) (i : Fin n) (hx : 0 < x) :
    (x + r w i) * delta (atomK w i x) = x * delta w := by
  rw [delta_atomK hw i hx, Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt (atomDen_pos hw i hx))]

theorem mul_r_twoK (hw : Full w) (hv : Full v) (i : Fin n) :
    delta (plus w v) * r (twoK w v) i = delta v * r w i + delta w * r v i := by
  rw [r_twoK, Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt (hw.plus hv).delta_pos)]

theorem mul_r_atomK (hw : Full w) (i : Fin n) (hx : 0 < x) (j : Fin n) :
    (x + r w i) * r (atomK w i x) j = x * r w j + (if j = i then 0 else delta w) := by
  rw [r_atomK, Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt (atomDen_pos hw i hx))]

/-- Coefficients in the opposite basis, switching between `Q / sigma` and `P`. -/
def invWeights (w : Fin n → Rat) : Fin n → Rat := scale (delta w)⁻¹ w

theorem delta_invWeights (hw : Full w) : delta (invWeights w) = (delta w)⁻¹ := by
  rw [invWeights, delta_scale, Rat.mul_assoc, Rat.mul_comm (delta w)⁻¹ (delta w),
    Rat.mul_inv_cancel _ (Rat.ne_of_gt hw.delta_pos), Rat.mul_one]

theorem Full.invWeights (hw : Full w) : Full (invWeights w) := by
  have hp := Rat.inv_pos.mpr hw.delta_pos
  refine ⟨fun i => Rat.mul_nonneg (Rat.le_of_lt hp) (hw.nonneg i), ?_⟩
  rwa [delta_invWeights hw]

theorem invWeights_invWeights (hw : Full w) : invWeights (invWeights w) = w := by
  change scale (delta (invWeights w))⁻¹ (invWeights w) = w
  rw [delta_invWeights hw, Rat.inv_inv]
  funext i
  rw [scale, invWeights, scale, ← Rat.mul_assoc,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt hw.delta_pos), Rat.one_mul]

private theorem inv_mix_apply {d e t : Rat} (hd : 0 < d) (he : 0 < e) (ht : 0 < t)
    (u v : Rat) : (d * e / t)⁻¹ * ((e * u + d * v) / t) = d⁻¹ * u + e⁻¹ * v := by
  simp only [Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv]
  calc
    _ = t * t⁻¹ * (e * e⁻¹ * (d⁻¹ * u) + d * d⁻¹ * (e⁻¹ * v)) := by grind
    _ = _ := by
      rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt ht), Rat.mul_inv_cancel _ (Rat.ne_of_gt he),
        Rat.mul_inv_cancel _ (Rat.ne_of_gt hd), Rat.one_mul, Rat.one_mul, Rat.one_mul]

theorem invWeights_twoK (hw : Full w) (hv : Full v) :
    invWeights (twoK w v) = plus (invWeights w) (invWeights v) := by
  funext i
  change (delta (twoK w v))⁻¹ * twoK w v i = (delta w)⁻¹ * w i + (delta v)⁻¹ * v i
  rw [delta_twoK hw hv, twoK_apply]
  exact inv_mix_apply hw.delta_pos hv.delta_pos (hw.plus hv).delta_pos _ _

theorem invWeights_atomK (hw : Full w) (i : Fin n) (hx : 0 < x) :
    invWeights (atomK w i x) = plus (invWeights w) (spike i x⁻¹) := by
  funext j
  change (delta (atomK w i x))⁻¹ * atomK w i x j =
    (delta w)⁻¹ * w j + (if j = i then x⁻¹ else 0)
  rw [delta_atomK hw i hx, atomK_apply, Rat.mul_comm x (delta w)]
  have h := inv_mix_apply hw.delta_pos hx (atomDen_pos hw i hx) (w j) (if j = i then 1 else 0)
  by_cases e : j = i <;> simpa [e] using h

theorem twoK_eq_invSum (hw : Full w) (hv : Full v) :
    twoK w v = invWeights (plus (invWeights w) (invWeights v)) := by
  rw [← invWeights_twoK hw hv, invWeights_invWeights (hw.twoK hv)]

theorem atomK_eq_invSum (hw : Full w) (i : Fin n) (hx : 0 < x) :
    atomK w i x = invWeights (plus (invWeights w) (spike i x⁻¹)) := by
  rw [← invWeights_atomK hw i hx, invWeights_invWeights (hw.atomK i hx)]

#print axioms twoK_apply
#print axioms atomK_apply
#print axioms atomDen_pos
#print axioms twoK_nonneg
#print axioms atomK_nonneg
#print axioms delta_twoK_num
#print axioms delta_atomK_num
#print axioms delta_twoK
#print axioms delta_atomK
#print axioms Full.twoK
#print axioms Full.atomK
#print axioms r_twoK
#print axioms r_atomK
#print axioms mul_delta_twoK
#print axioms mul_delta_atomK
#print axioms mul_r_twoK
#print axioms mul_r_atomK
#print axioms delta_invWeights
#print axioms Full.invWeights
#print axioms invWeights_invWeights
#print axioms invWeights_twoK
#print axioms invWeights_atomK
#print axioms twoK_eq_invSum
#print axioms atomK_eq_invSum

end CCV.Four
