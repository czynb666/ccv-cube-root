import CCV.IndexExpr.Subst

namespace CCV.SeedCursor
open Registers IndexExpr

variable {v : Nat}

/-- Count the multiples of the reduced denominator in `[1,d]`. -/
def gcdExpr (d a : Expr v) : Expr v :=
  .sum d (.iteLt (a.wk * (.var 0 + 1) % d.wk) 1 1 0)

private theorem period {d : Nat} (hd : 0 < d) (a i : Nat) :
    d ∣ a * i ↔ d / d.gcd a ∣ i := by
  rw [← Nat.mul_dvd_mul_iff_left (b := d / d.gcd a) (Nat.gcd_pos_of_pos_left a hd),
    Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)]
  constructor
  · intro h
    rw [← Nat.gcd_mul_right]
    exact Nat.dvd_gcd (Nat.dvd_mul_right d i) h
  · intro h
    exact Nat.dvd_trans h (Nat.mul_dvd_mul_right (Nat.gcd_dvd_right d a) i)

private theorem count {d : Nat} (hd : 0 < d) (a k : Nat) :
    total (fun i => if a * (i+1) % d < 1 then 1 else 0) k = k / (d / d.gcd a) := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total, ih, Nat.succ_div]
    simp only [Nat.lt_one_iff, ← Nat.dvd_iff_mod_eq_zero, period hd]

theorem eval_gcdExpr (d a : Expr v) (z : Nat) (x : Bank v) (hd : 0 < d.eval z x) :
    (gcdExpr d a).eval z x = (d.eval z x).gcd (a.eval z x) := by
  change total (fun i => if a.wk.eval z (push i x) * (i+1) % d.wk.eval z (push i x) < 1
    then 1 else 0) (d.eval z x) = _
  simp only [Expr.eval_wk]
  exact (count hd (a.eval z x) (d.eval z x)).trans
    (Nat.div_div_self (Nat.gcd_dvd_left _ _) (Nat.ne_of_gt hd))

#print axioms eval_gcdExpr

end CCV.SeedCursor
