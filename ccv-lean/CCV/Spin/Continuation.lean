import CCV.Spin.Backsolve
import CCV.Spin.Round
import CCV.Spin.Solve

namespace CCV.Spin

open CCV.Ball

variable {n m k L g : Nat} {V : Type} [Space V] {l D e : Rat}

theorem Rep.pd_of_lower (R : Rep n V) {A : Mat n} (hl : 0 < l)
    (h : Lower l (R.op A)) : R.PD A := by
  intro v hv; have := Rat.mul_pos hl hv; have := h v; grind

theorem Rep.solve_left (R : Rep n V) {A : Mat n} (h : R.PD A) :
    InvPair (jordan A) (linv A) :=
  ⟨Solve.linv_right (Rat.ne_of_gt (R.a_pos h)) (Rat.ne_of_gt (R.det_pos h)),
    Solve.linv_left (Rat.ne_of_gt (R.a_pos h)) (Rat.ne_of_gt (R.det_pos h))⟩

namespace Box

variable (R : Rep n V) {A s : Mat n} {C : Nat → Mat n}

/-- Inverting the entire lifted row needs no separate input assumption about
    the center or endpoint: their definite lower tests follow from the ball. -/
theorem inverse_of_ball (hl : 0 < l) (ha : R.PD A)
    (h : InBall l (diag (L := L) (R.op A)) (lift R C s)) :
    R.PD (C 0) ∧ R.PD s ∧ InvPair (lift (L := L) R C s) (backsolve R C s) := by
  let t := tests R C s L A
  have hx := (layout L V).sa (L := L) (diagonal (R.op A)) (R.op_sa A)
  have pos {X : Mat n} (hh : Sandwich l (R.op A) (R.op X)) : R.PD X := by
    intro v hv; have := Rat.mul_pos hl (ha v hv); have := (hh v).1; grind
  have hc := pos (X := C 0) (t.center h hx)
  have hs := pos (X := s) (h.star_sandwich hx t.star t.diagStar t.endpoint)
  exact ⟨hc, hs, lift_inv R C s L (Rat.ne_of_gt (R.det_pos hc)) (Rat.ne_of_gt (R.det_pos hs))⟩

theorem inverse_row (hD : 0 < D) (he : 0 ≤ e) (hb : 2 * (k : Rat) * D * e ≤ 1/6)
    (hx : Lower (1/D) (R.op A))
    (h : Chain .series D e k (diag (L := L) (R.op A)) (lift R C s)) :
    Chain .series D e k (diag (L := L) (R.op (inv A))) (backsolve R C s) := by
  have ha := R.pd_of_lower (reciprocal_pos hD) hx
  have hl : 0 < rate .series D e k := by have := (rate_bounds .series hD he hb).1; grind
  obtain ⟨hc,hs,_⟩ := inverse_of_ball R hl ha (L := L) (C := C) (s := s) (h.sound hD he hb)
  exact chain_inverse R C s h ha hc hs

theorem rounded_row (T : Rep (m+1) V) {X z : Mat (m+1)} {F : Nat → Mat (m+1)}
    (hn : 2 ≤ m+1) (hg : 0 < g) (hc : ∀ i, i < L+1 → Centered (F i))
    (hD : 1 ≤ D) (he : 0 ≤ e) (hb : 2 * (k : Rat) * D * e ≤ 1/6)
    (hlo : Lower (1/D) (T.op X)) (hhi : Upper D (T.op X))
    (h : Chain .series D e k (diag (L := L) (T.op X)) (lift T F z))
    (ht : 4 * D * (1/4)^(L+1) ≤ 1 / (g : Rat))
    (hs : 2 * (↑(m+1) : Rat) * (1 / (g : Rat)) ≤ 1/(12*D)) :
    let y := Grid.rounded g (eval F (L+1))
    Near (2 * (↑(m+1) : Rat) * (1 / (g : Rat))) (T.op y) (T.op z) ∧
      T.PD y ∧ Lower (1/(4*D)) (T.op y) ∧ Upper (4*D) (T.op y) := by
  have hp : 0 < D := by grind
  have ball : InBall (rate .series D e k) (diag (L := L) (T.op X)) (lift T F z) := h.sound hp he hb
  have rate' := (rate_bounds .series hp he hb).1
  have px := hlo.psd (Rat.le_of_lt (reciprocal_pos hp))
  have near := rounded_tail T F X z hn hg hc ball rate' px hhi ht
  have hz := (readout T F z ball rate' px hhi).1
  have low := near.rounded_lower hp hs (hz.endpoint_lower hp rate' hlo)
  exact ⟨near, T.pd_of_lower (reciprocal_pos (by grind : 0 < 4 * D)) low,
    low, near.rounded_upper hD hs (hz.endpoint_upper hp rate' hhi)⟩

#print axioms Rep.solve_left
#print axioms inverse_of_ball
#print axioms inverse_row
#print axioms rounded_row

end Box
end CCV.Spin
