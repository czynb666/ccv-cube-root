import CCV.Ball.Inverse
import CCV.Ball.Linear
import CCV.Ball.Order
import CCV.Ball.Residual

namespace CCV.Ball

inductive Kind where
  | series
  | center

variable {V : Type} [Space V] {X T : V → V} {k : Nat} {D e l : Rat} {mode : Kind}

def rate (mode : Kind) (D e : Rat) (k : Nat) : Rat :=
  (match mode with | .series => 1/2 | .center => 1) - (k : Rat)*D*e

def Fits (mode : Kind) (l : Rat) (X T : V → V) : Prop :=
  match mode with
  | .series => InBall l X T
  | .center => Sandwich l X T

def Seed (mode : Kind) (X T : V → V) : Prop :=
  match mode with
  | .series => ∃ (r : Rat) (S : V → V), 0 < r ∧ (∀ u, 4 * N (S u) ≤ N u) ∧
      X = scaleOp r id ∧ T = scaleOp r (posSource S)
  | .center => T = X

/-- A frozen expression, indexed by residual depth. A reciprocal source is an
    inverse of a shifted source. Neither its inverse nor any coefficient is chosen here. -/
inductive Chain (mode : Kind) (D e : Rat) : Nat → {V : Type} → [Space V] →
    (V → V) → (V → V) → Prop where
  | seed {V : Type} [Space V] {X T : V → V} (h : Seed mode X T) : Chain mode D e 0 X T
  | inverse {k : Nat} {V : Type} [Space V] {X T Xi Ti : V → V}
      (prior : Chain mode D e k X T) (sx : SA X) (px : PSD X) (st : mode = .center → SA T)
      (ix : InvPair X Xi) (it : InvPair T Ti) : Chain mode D e k Xi Ti
  | linear {k : Nat} {V ι : Type} [Space V] {W : ι → Type} [∀ i, Space (W i)]
      {is : List ι} {w : ι → Rat} {A B : (i : ι) → W i → W i}
      (C : (i : ι) → Congruence V (W i)) (hw : ∀ i ∈ is, 0 ≤ w i)
      (parents : ∀ i ∈ is, Chain mode D e k (A i) (B i)) :
      Chain mode D e k (weightedRow is w C A) (weightedRow is w C B)
  | perturb {k : Nat} {V : Type} [Space V] {X T Z : V → V}
      (prior : Chain mode D e k X T) (hx : Lower (1/D) X) (hn : Near e Z T)
      (hs : mode = .series → SA (fun u => subV (Z u) (T u))) : Chain mode D e (k+1) X Z

theorem rate_succ (mode : Kind) (D e : Rat) (k : Nat) :
    rate mode D e (k+1) = rate mode D e k - D*e := by
  unfold rate
  rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 by decide +kernel]
  grind

theorem rate_bounds (mode : Kind) (hD : 0 < D) (he : 0 ≤ e)
    (hb : 2*(k : Rat)*D*e ≤ 1/6) : 5/12 ≤ rate mode D e k ∧ rate mode D e k ≤ 1 ∧
    (mode = .series → rate mode D e k < 1) ∧ (mode = .center → 11/12 ≤ rate mode D e k) := by
  have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) (Rat.le_of_lt hD)) he
  cases mode <;> simp only [rate] <;> grind

theorem subbudget {j : Nat} (hD : 0 < D) (he : 0 ≤ e) (hj : j ≤ k)
    (hb : 2*(k : Rat)*D*e ≤ 1/6) : 2*(j : Rat)*D*e ≤ 1/6 := by
  have h := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hj)
    (Rat.mul_nonneg (Rat.le_of_lt hD) he)
  grind

/-- Padding shorter branches costs only the unused depth allowance. -/
theorem Chain.pad {m : Nat} (h : Chain mode D e k X T) (hx : Lower (1/D) X)
    (he : 0 ≤ e) (hkm : k ≤ m) : Chain mode D e m X T := by
  induction hkm with
  | refl => exact h
  | step _ ih =>
    apply ih.perturb hx
    · intro u
      have := Rat.mul_nonneg he (N_nonneg u)
      grind
    · intro _ u v
      rw [ip_sub_right, ip_sub_left]
      grind

private theorem seed_fits (hs : Seed mode X T) (D e : Rat) : Fits mode (rate mode D e 0) X T := by
  have hz : ((0 : Nat) : Rat) = 0 := by decide +kernel
  cases mode with
  | series =>
    obtain ⟨r, S, hr, hS, hX, hT⟩ := hs
    rw [hX, hT, show rate .series D e 0 = 1/2 by simp only [rate, hz]; grind]
    exact inBall_scaledSource hr hS
  | center =>
    change T = X at hs
    rw [hs, show rate .center D e 0 = 1 by simp only [rate, hz]; grind]
    intro u
    grind

theorem Chain.sound (h : Chain mode D e k X T) (hD : 0 < D) (he : 0 ≤ e)
    (hb : 2*(k : Rat)*D*e ≤ 1/6) : Fits mode (rate mode D e k) X T := by
  induction h with
  | seed hs => exact seed_fits hs D e
  | @inverse j _ _ _ _ _ _ _ sx px st ix it ih =>
    have hh := ih hb
    have hr := rate_bounds mode hD he hb
    have hp : 0 < rate mode D e j := by grind
    cases mode with
    | series => exact InBall.inv hh hp (hr.2.2.1 rfl) sx px ix it
    | center => exact sandwich_inverse hp sx px (st rfl) ix.1 it.1 hh
  | linear C hw _ ih =>
    cases mode with
    | series => exact InBall.weightedRow C hw (fun i hi => ih i hi hb)
    | center => exact Sandwich.weightedRow C hw (fun i hi => ih i hi hb)
  | @perturb j _ _ _ _ _ _ hx hn hs ih =>
    have hprev := subbudget hD he (Nat.le_succ j) hb
    have ht := ih hprev
    have hu := (rate_bounds mode hD he hprev).2.1
    have hp : 0 < rate mode D e (j+1) := by
      have := (rate_bounds mode hD he hb).1
      grind
    rw [rate_succ] at hp ⊢
    cases mode with
    | series => exact InBall.perturb ht hx hn (hs rfl) hD he hu hp
    | center => exact Sandwich.perturb ht hx hn hD he hu hp

theorem Chain.center_error (h : Chain .center D e k X T) (hD : 0 < D) (he : 0 ≤ e)
    (hb : 2*(k : Rat)*D*e ≤ 1/6) (hx : Upper D X) : Near (2*(k : Rat)*D^2*e) T X := by
  have ht : Sandwich (rate .center D e k) X T := h.sound hD he hb
  have hb' := rate_bounds .center hD he hb
  have hl := hb'.2.2.2 rfl
  exact ht.center_error hx (Rat.le_of_lt hD) (by grind) hb'.2.1 (by simp only [rate]; grind)

#print axioms rate_bounds
#print axioms Chain.pad
#print axioms Chain.sound
#print axioms Chain.center_error

end CCV.Ball
