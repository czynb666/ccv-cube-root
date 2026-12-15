import CCV.Pressure.Order

namespace CCV.Pressure

open Lean.Grind

attribute [local instance] Semiring.natCast

variable {K : Type} [Field K]

/-- Upper bound for a weighted station after `n` complete squares. -/
def budget (R : K) : Nat → K
  | 0 => R
  | n+1 => budget R n + (3 * 2^(n+1) - 4) * (1 / R)

/-- In square `n+1`, multiply the weight at station `a-b` by `2^b`.
The negative last term pays for horizontal motion through a row. -/
def envelope (R : K) (n a b : Nat) : K :=
  2^b * (budget R n + (3 * 2^a - 2) * (1 / R)) - 2^a * (1 / R)

theorem budget_closed (R : K) (n : Nat) :
    budget R n = R + (6 * 2^n - 4 * NatCast.natCast n - 6) * (1 / R) := by
  induction n with
  | zero => rw [budget, Semiring.pow_zero]; grind
  | succ n ih => rw [budget, ih, Semiring.pow_succ]; grind

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {R x y : K} {n a b : Nat} {g : Ops K}

theorem two_pow_ge_one (n : Nat) : 1 ≤ (2 : K)^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind
  | succ n ih => rw [Semiring.pow_succ]; grind

theorem two_pow_pos (n : Nat) : 0 < (2 : K)^n := by
  have := two_pow_ge_one (K := K) n
  grind

theorem two_pow_mono (h : a ≤ b) : (2 : K)^a ≤ 2^b := by
  have u := two_pow_ge_one (K := K) (b-a)
  have p := two_pow_pos (K := K) a
  have t := mul_le_l u (show 0 ≤ (2 : K)^a by grind)
  rw [Semiring.mul_one, ← Semiring.pow_add, Nat.add_sub_of_le h] at t
  exact t

theorem budget_ge (h : 0 < R) (n : Nat) : R ≤ budget R n := by
  induction n with
  | zero => rw [budget]; grind
  | succ n ih =>
    have p := two_pow_ge_one (K := K) n
    have inc : 0 ≤ (3 * (2 : K)^(n+1) - 4) * (1 / R) :=
      nn_mul (by rw [Semiring.pow_succ]; grind) (by have := pos_div OrderedRing.zero_lt_one h; grind)
    rw [budget]; grind

def AtCell (R : K) (n a b : Nat) (x : K) : Prop := 2^a * x ≤ envelope R n a b

theorem cell_start_row (h : 0 < R) (hx : 2^a * x ≤ budget R n) : AtCell R n a 0 x := by
  have p := two_pow_ge_one (K := K) a
  have t := pos_div OrderedRing.zero_lt_one h
  have u := nn_mul (show 0 ≤ 2 * (2 : K)^a - 2 by grind) (show 0 ≤ 1 / R by grind)
  have e : envelope R n a 0 = budget R n + (2 * 2^a - 2) * (1 / R) := by
    rw [envelope, Semiring.pow_zero]; grind
  unfold AtCell
  rw [e]; grind

theorem cell_start_col (h : 0 < R) (hx : x ≤ R) : AtCell R n 0 b x := by
  have u := budget_ge h n
  have p := two_pow_ge_one (K := K) b
  have t := pos_div OrderedRing.zero_lt_one h
  have inc := nn_mul (show 0 ≤ (2 : K)^b - 1 by grind) (show 0 ≤ 1 / R by grind)
  have ub := mul_le_r p (show 0 ≤ budget R n by grind)
  have e : envelope R n 0 b = 2^b * budget R n + (2^b - 1) * (1 / R) := by
    rw [envelope, Semiring.pow_zero]; grind
  unfold AtCell
  rw [e, Semiring.pow_zero]; grind

theorem cell_join (tr : Transport R g) (vx : Valid R x) (vy : Valid R y)
    (hx : AtCell R n a b x) (hy : AtCell R n a b y) : AtCell R n a (b+1) (g.join x y) := by
  have hp := two_pow_pos (K := K) a
  have u := mul_le_l (tr.join_le vx vy) (show 0 ≤ (2 : K)^a by grind)
  rw [Semiring.left_distrib, Semiring.left_distrib] at u
  have e : envelope R n a (b+1) = 2 * envelope R n a b + 2^a * (1 / R) := by
    rw [envelope, envelope, Semiring.pow_succ]; grind
  unfold AtCell at *
  rw [e]; grind

theorem cell_meet (h : 0 < R) (tr : Transport R g) (vx : Valid R x) (vy : Valid R y)
    (hx : AtCell R n a b x) (hy : AtCell R n a b y) : AtCell R n (a+1) b (g.meet x y) := by
  have hp := two_pow_pos (K := K) a
  have hb := two_pow_ge_one (K := K) b
  have t := pos_div OrderedRing.zero_lt_one h
  have p := pos_mul hp t
  have inc := nn_mul (show 0 ≤ 3 * ((2 : K)^b - 1) by grind)
    (show 0 ≤ (2 : K)^a * (1 / R) by grind)
  have e : envelope R n (a+1) b = envelope R n a b + 2^a * (2 * (1 / R)) +
      3 * (2^b - 1) * (2^a * (1 / R)) := by
    rw [envelope, envelope, Semiring.pow_succ]; grind
  unfold AtCell at *
  have u : 2 * g.meet x y ≤ envelope R n a b / 2^a + 2 * (1 / R) := by
    apply tr.meet_le vx vy
    · rw [le_div hp, CommSemiring.mul_comm]; exact hx
    · rw [le_div hp, CommSemiring.mul_comm]; exact hy
  have v := mul_le_r u (show 0 ≤ (2 : K)^a by grind)
  rw [Semiring.right_distrib, div_cancel_pos _ hp, CommSemiring.mul_comm (2 * (1 / R)),
    CommSemiring.mul_comm (2 * g.meet x y), ← Semiring.mul_assoc, ← Semiring.pow_succ] at v
  rw [e]; grind

theorem cell_end_col (h : 0 < R) (hb : b < n + 1) (hx : AtCell R n (n+1) b x) :
    2^(n-b+1) * x ≤ budget R (n+1) := by
  have p := two_pow_mono (K := K) (show b+1 ≤ n+1 by omega)
  rw [Semiring.pow_succ _ b] at p
  have t := pos_div OrderedRing.zero_lt_one h
  have inc := nn_mul (show 0 ≤ (2 : K)^(n+1) - 2 * 2^b by grind) (show 0 ≤ 1 / R by grind)
  have e : envelope R n (n+1) b = budget R (n+1) * 2^b -
      (2^(n+1) - 2 * 2^b) * (1 / R) := by rw [envelope, budget]; grind
  apply (cancel_le (two_pow_pos b)).mp
  rw [Semiring.mul_assoc, CommSemiring.mul_comm x, ← Semiring.mul_assoc, ← Semiring.pow_add,
    show n - b + 1 + b = n+1 by omega]
  unfold AtCell at hx
  rw [e] at hx
  grind

theorem budget_small (h : (12 : K) ≤ R) (cap : R ≤ 2^n) : budget R (n+1) < (2 : K)^(n+1) := by
  have hp : 0 < R := by grind
  have t := pos_div OrderedRing.zero_lt_one hp
  have c : 6 * (1 / R) ≤ 1 / 2 := by
    have e : 6 * (1 / R) = 6 / R := by rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
    have h2 : (0 : K) < 2 := by grind
    rw [e, div_le hp, ← cancel_le h2, Semiring.mul_assoc, CommSemiring.mul_comm R,
      ← Semiring.mul_assoc, div_cancel_pos _ h2, Semiring.one_mul]
    grind
  have p := two_pow_pos (K := K) (n+1)
  have b := mul_le_l c (show 0 ≤ (2 : K)^(n+1) by grind)
  have e : (2 : K)^(n+1) * (1/2) = 2^n := by
    rw [Semiring.pow_succ, Semiring.mul_assoc, CommSemiring.mul_comm (2 : K) (1 / 2),
      div_cancel_pos _ (show (0 : K) < 2 by grind), Semiring.mul_one]
  rw [e] at b
  have q : (0 : K) ≤ NatCast.natCast (n+1) := by grind
  have l := pos_mul (show (0 : K) < 4 * NatCast.natCast (n+1) + 6 by grind) t
  have f : budget R (n+1) = R + 2^(n+1) * (6 * (1 / R)) - (4 * NatCast.natCast (n+1) + 6) * (1 / R) := by
    rw [budget_closed]; grind
  rw [f, Semiring.pow_succ]
  rw [Semiring.pow_succ] at b
  grind

#print axioms budget_closed
#print axioms cell_meet
#print axioms cell_join
#print axioms budget_small

end CCV.Pressure
