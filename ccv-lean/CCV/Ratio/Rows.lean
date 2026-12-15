import CCV.Ratio.Base

namespace CCV.Ratio

-- The same forward sweep builds the rows and the coefficients of one inverse.
private def sweep {α : Type} (seed : α) (step : Nat → (Nat → α) → α) : Nat → Nat → α
  | 0 => fun _ => seed
  | n+1 =>
    let old := sweep seed step n
    let next := step n old
    fun i => if i = n then next else old i

private theorem sweep_at {α : Type} {seed : α} {step : Nat → (Nat → α) → α}
    {i n : Nat} (hi : i < n) : sweep seed step n i = step i (sweep seed step i) := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    by_cases e : i = n
    · subst i; simp only [sweep, ite_true]
    · simp only [sweep, ite_eq_right e, ih (by omega)]

private theorem sweep_eq {α : Type} {seed : α} {step : Nat → (Nat → α) → α}
    {i n : Nat} (hi : i < n)
    (congr : ∀ x y, (∀ j, j < i → x j = y j) → step i x = step i y) :
    sweep seed step n i = step i (sweep seed step n) := by
  rw [sweep_at hi]
  apply congr
  intro j hj
  rw [sweep_at hj, sweep_at (Nat.lt_trans hj hi)]

private def invStep (c : Seq) : Nat → Seq → Rat
  | 0, _ => 1
  | n+1, d => -c (n+1) - rs n (fun i => c (i+1) * d (n-i))

def inverse (B : Nat) (c : Seq) : Seq := sweep 0 (invStep c) (B+1)

theorem inverse_spec (B : Nat) (c : Seq) : Recip B c (inverse B c) := by
  unfold inverse
  constructor
  · rw [sweep_at (Nat.zero_lt_succ B)]; rfl
  intro n hn
  apply sweep_eq (Nat.succ_lt_succ hn)
  intro x y he
  simp only [invStep]
  congr 1
  apply rs_congr
  intro i _
  rw [he (n-i) (Nat.lt_succ_of_le (Nat.sub_le n i))]

inductive Row where
  | plus
  | minus
  | inv (a : Nat)
  | avg (a b : Nat)

def Row.earlier (i : Nat) : Row → Prop
  | .plus | .minus => True
  | .inv a => a < i
  | .avg a b => a < i ∧ b < i

def Topo (m : Nat) (g : Nat → Row) : Prop := ∀ i, i < m → Row.earlier i (g i)

def Weights (m : Nat) (g : Nat → Row) (q : Seq) : Prop :=
  ∀ i, i < m → ∀ a b, g i = .avg a b → 0 ≤ q i ∧ q i ≤ 1

def Row.eval {α : Type} (p n : α) (r : α → α) (w : Rat → α → α → α)
    (q : Rat) (x : Nat → α) : Row → α
  | .plus => p
  | .minus => n
  | .inv a => r (x a)
  | .avg a b => w q (x a) (x b)

variable {m i B : Nat} {g : Nat → Row} {q : Seq}

private theorem eval_eq {α : Type} {seed p n : α} {r : α → α} {w : Rat → α → α → α}
    (ht : Topo m g) (hi : i < m) :
    let x := sweep seed (fun j z => Row.eval p n r w (q j) z (g j)) m
    x i = Row.eval p n r w (q i) x (g i) := by
  apply sweep_eq hi
  intro x y he
  have h := ht i hi
  cases e : g i with
  | plus | minus => rfl
  | inv a =>
    rw [e] at h
    rw [Row.eval, Row.eval, he a h]
  | avg a b =>
    rw [e] at h
    rw [Row.eval, Row.eval, he a h.1, he b h.2]

/-- The computed coefficients do not use the auxiliary evaluation at 1/8. -/
def coeffs (B m : Nat) (g : Nat → Row) (q : Seq) : Nat → Seq :=
  sweep unit (fun i z => Row.eval pos neg (inverse B) blend (q i) z (g i)) m

def scale (m : Nat) (g : Nat → Row) (q : Seq) : Seq :=
  sweep 1 (fun i z => Row.eval (9/8) (8/9) (fun a => 1/a) mix (q i) z (g i)) m

theorem coeffs_eq (ht : Topo m g) (hi : i < m) :
    coeffs B m g q i = Row.eval pos neg (inverse B) blend (q i) (coeffs B m g q) (g i) :=
  eval_eq ht hi

theorem scale_spec (ht : Topo m g) (hi : i < m) :
    scale m g q i = Row.eval (9/8) (8/9) (fun a => 1/a) mix (q i) (scale m g q) (g i) :=
  eval_eq ht hi

def Agree (B : Nat) (c d : Seq) : Prop := ∀ k, k ≤ B → c k = d k

/-- A finite row equation, also applicable to tables from other coefficient algorithms. -/
def Equation (B : Nat) (c : Nat → Seq) (i : Nat) (w : Rat) : Row → Prop
  | .plus => Agree B (c i) pos
  | .minus => Agree B (c i) neg
  | .inv a => Recip B (c a) (c i)
  | .avg a b => Agree B (c i) (blend w (c a) (c b))

theorem coeffs_spec (ht : Topo m g) (hi : i < m) :
    Equation B (coeffs B m g q) i (q i) (g i) := by
  have e := coeffs_eq (B := B) (q := q) ht hi
  cases h : g i <;> rw [h, Row.eval] at e <;> rw [Equation, e]
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · exact inverse_spec _ _
  · exact fun _ _ => rfl

#print axioms inverse_spec
#print axioms coeffs_spec
#print axioms scale_spec

end CCV.Ratio
