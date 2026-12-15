import CCV.Ball.Endpoint
import CCV.Ball.Linear
import CCV.Ball.Residual

namespace CCV.Ball

variable {V : Type} [Space V] {X Y S F G : V → V} {D δ e t τ : Rat} {n : Nat}

theorem Near.symm (h : Near e X Y) : Near e Y X := by
  intro u
  have := h u
  grind

theorem Near.trans (h : Near e X Y) (k : Near t Y S) : Near (e+t) X S := by
  intro u
  have h₁ := h u
  have h₂ := k u
  grind

theorem Near.mono (h : Near e X Y) (het : e ≤ t) : Near t X Y := by
  intro u
  have h₁ := h u
  have h₂ := Rat.mul_le_mul_of_nonneg_right het (N_nonneg u)
  grind

def diff (X Y : V → V) (u : V) : V := subV (X u) (Y u)

theorem q_diff (X Y : V → V) (u : V) : q (diff X Y) u = q X u - q Y u :=
  ip_sub_right _ _ _

/-- With S the frozen endpoint, F is its unperturbed row; G uses rounded parents. -/
theorem residual_identity (Y G S F : V → V) (u : V) :
    q (diff Y G) u - q (diff S F) u = q Y u - q S u + (q F u - q G u) := by
  rw [q_diff, q_diff]
  grind

/-- One simultaneous update at a fixed scale, with no bound on the old residual. -/
inductive RowChange (D δ : Rat) : (V → V) → (V → V) → Prop where
  | source (F : V → V) : RowChange D δ F F
  | linear {ι : Type} {W : ι → Type} [∀ i, Space (W i)] {is : List ι} {w : ι → Rat}
      {A B : (i : ι) → W i → W i} (C : (i : ι) → Congruence V (W i))
      (hw : ∀ i ∈ is, 0 ≤ w i) (hp : ∀ i ∈ is, Near δ (A i) (B i))
      (hn : Upper 2 (weightedRow is w C (fun _ => id))) :
      RowChange D δ (weightedRow is w C A) (weightedRow is w C B)
  | inverse {Y S Yi Si : V → V} (hp : Near δ Y S) (hs : Lower (1/(3*D)) S)
      (sy : SA Y) (ss : SA S) (iy : ∀ u, Y (Yi u) = u) (is : ∀ u, S (Si u) = u) :
      RowChange D δ Yi Si

private theorem sq_ge_one (hD : 1 ≤ D) : 1 ≤ D^2 := by
  have := Rat.mul_le_mul_of_nonneg_left hD (show 0 ≤ D by grind)
  grind

theorem RowChange.bound (h : RowChange D δ G F) (hD : 1 ≤ D)
    (hp : 0 ≤ δ) (hδ : δ ≤ 1/(12*D)) : Near (12*D^2*δ) G F := by
  have h₀ := Rat.mul_le_mul_of_nonneg_right (sq_ge_one hD) hp
  cases h with
  | source F =>
    have hr : Near 0 F F := by intro u; grind
    exact hr.mono (by grind)
  | linear C hw hnear hn =>
    exact (near_weightedRow_of_upper C hp hw hnear hn).mono (by grind)
  | inverse hnear hs sy ss iy is =>
    exact hnear.inverse_12 (by grind) hp hδ hs sy ss iy is

theorem RowChange.increment (h : RowChange D δ G F) (hD : 1 ≤ D)
    (hp : 0 ≤ δ) (hδ : δ ≤ 1/(12*D)) (hy : Near δ Y S) :
    Near (δ + 12*D^2*δ) (diff Y G) (diff S F) := by
  intro u
  rw [residual_identity]
  have h₁ := hy u
  have h₂ := (h.bound hD hp hδ) u
  grind

theorem delta_nonneg (n : Nat) (ht : 0 ≤ τ) : 0 ≤ 2*(n : Rat)*τ :=
  Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) ht

theorem stage_allowance (n : Nat) (hD : 1 ≤ D) (ht : 0 ≤ τ) :
    2*(n : Rat)*τ + 12*D^2*(2*(n : Rat)*τ) ≤ 32*(n : Rat)*D^2*τ := by
  have h := Rat.mul_le_mul_of_nonneg_right (sq_ge_one hD) (delta_nonneg n ht)
  have := delta_nonneg n ht
  grind

/-- The old residual enters with coefficient one, also at an inverse row. -/
theorem RowChange.residual_step (h : RowChange D (2*(n : Rat)*τ) G F) (hD : 1 ≤ D)
    (ht : 0 ≤ τ) (hδ : 2*(n : Rat)*τ ≤ 1/(12*D)) (hy : Near (2*(n : Rat)*τ) Y S)
    (hold : Err e (diff S F)) :
    Near (32*(n : Rat)*D^2*τ) (diff Y G) (diff S F) ∧
    Err (e + 32*(n : Rat)*D^2*τ) (diff Y G) := by
  have hinc := (h.increment hD (delta_nonneg n ht) hδ hy).mono (stage_allowance n hD ht)
  refine ⟨hinc, ?_, ?_⟩
  · intro u
    have h₁ := (hinc u).1
    have h₂ := hold.1 u
    grind
  · intro u
    have h₁ := (hinc u).2
    have h₂ := hold.2 u
    grind

#print axioms residual_identity
#print axioms RowChange.bound
#print axioms RowChange.increment
#print axioms stage_allowance
#print axioms RowChange.residual_step

end CCV.Ball
