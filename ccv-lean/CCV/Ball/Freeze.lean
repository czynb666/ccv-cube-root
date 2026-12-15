import CCV.Ball.Layout
import CCV.Ball.Stage

namespace CCV.Ball

variable {V W : Type} [Space V] [Space W] {L k n : Nat} {D e τ : Rat}
    {X T E : V → V} {A Y F : W → W}

theorem SA.diff (hy : SA Y) (hf : SA F) : SA (diff Y F) := by
  intro u v
  unfold CCV.Ball.diff
  rw [ip_sub_left, ip_sub_right, hy, hf]

private theorem parallelogram (hx : SA X) (u v : V) :
    q X (addV u v) + q X (subV u v) = 2 * (q X u + q X v) := by
  unfold q
  rw [ip_add_left, ip_sub_left, hx u (addV u v), hx v (addV u v),
    hx u (subV u v), hx v (subV u v), ip_add_right, ip_add_right, ip_sub_right,
    ip_sub_right, hx u u, hx v v]
  grind

/-- The intermediate lower bound on the gain, before discarding its nonnegative part. -/
theorem residual_gain {l : Rat} (hD : 0 < D) (he : 0 ≤ e) (hl : l ≤ 1) (hk : 0 < l-D*e)
    (hx : Lower (1/D) X) (sx : SA X) (hr : Err e E) (se : SA E) (T : V → V) (u v : V) :
    0 ≤ D*e*(q X u + q X v) - 2 * ip v (E u) ∧
    D*e*(q X u + q X v) - 2 * ip v (E u) ≤
      B (l-D*e) X (fun w => addV (T w) (E w)) u v - B l X T u v := by
  constructor
  · have h₁ := Rat.mul_le_mul_of_nonneg_left (lower_unit hD hx u) he
    have h₂ := Rat.mul_le_mul_of_nonneg_left (lower_unit hD hx v) he
    have h₃ := (hr.polarize se u v).2
    grind
  · have hp := hx.psd (Rat.le_of_lt (reciprocal_pos hD)) (addV u v)
    have hi := Rat.mul_le_mul_of_nonneg_right
      (reciprocal_drop hl (Rat.mul_nonneg (Rat.le_of_lt hD) he) hk) hp
    have hn := congrArg (fun r => D*e*r) (parallelogram sx u v)
    unfold B
    rw [ip_add_right]
    grind

/-- The old center has local defect Y - F, where F uses the old parents. -/
theorem Chain.at_center (h : Chain .center D e k A F) (ha : Lower (1/D) A)
    (hold : Near e Y F) : Chain .center D e (k+1) A Y :=
  h.perturb ha hold (by intro he; cases he)

/-- Freeze precisely the old defect, on every slot including the star. -/
theorem Layout.freeze (g : Layout L V W) (h : Chain .series D e k X T)
    (hx : g.Diagonal X A) (ha : Lower (1/D) A) (hr : g.Diagonal E (diff Y F))
    (hy : SA Y) (hf : SA F) (hold : Near e Y F) :
    Chain .series D e (k+1) X (fun u => addV (T u) (E u)) := by
  have hs := g.sa hr (hy.diff hf)
  have he := g.err hr (err_sub_iff_near.mpr hold)
  apply h.perturb (g.lower hx ha)
  · intro u
    unfold q
    rw [ip_add_right]
    have h₁ := he.1 u
    have h₂ := he.2 u
    unfold q at h₁ h₂
    grind
  · intro _ u v
    rw [ip_sub_right, ip_add_right, ip_sub_left, ip_add_left, hs]
    grind

/-- Transfer the residual bound using the endpoint equation only on quadratic tests.
    F and G are the new-scale rows on endpoint and rounded parents, respectively. -/
theorem RowChange.frozen_step {G S R : W → W} (h : RowChange D (2*(n : Rat)*τ) G F)
    (hD : 1 ≤ D) (ht : 0 ≤ τ) (hδ : 2*(n : Rat)*τ ≤ 1/(12*D))
    (hy : Near (2*(n : Rat)*τ) Y S) (hr : Err e R)
    (hfrozen : ∀ u, q S u = q F u + q R u) :
    Near (32*(n : Rat)*D^2*τ) (diff Y G) R ∧ Near (e + 32*(n : Rat)*D^2*τ) Y G := by
  have hs (u : W) : q (diff S F) u = q R u := by
    rw [q_diff, hfrozen u]
    grind
  have hold : Err e (diff S F) := by
    constructor <;> intro u <;> rw [hs]
    · exact hr.1 u
    · exact hr.2 u
  obtain ⟨hinc, hnew⟩ := h.residual_step hD ht hδ hy hold
  refine ⟨?_, err_sub_iff_near.mp hnew⟩
  intro u
  have hv := hinc u
  rwa [hs] at hv

#print axioms residual_gain
#print axioms Chain.at_center
#print axioms Layout.freeze
#print axioms RowChange.frozen_step

end CCV.Ball
