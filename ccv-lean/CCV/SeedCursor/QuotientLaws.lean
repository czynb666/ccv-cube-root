import CCV.SeedCursor.Quotient

namespace CCV.SeedCursor.Q
open IndexExpr Registers

variable {v z : Nat} {x : Bank v} {a b : Q v}

theorem valid_ofNat (i : Expr v) (z : Nat) (x : Bank v) : (ofNat i).Valid z x := Nat.zero_lt_one
theorem valid_zero (z : Nat) (x : Bank v) : zero.Valid z x := Nat.zero_lt_one
theorem valid_one (z : Nat) (x : Bank v) : one.Valid z x := Nat.zero_lt_one
theorem Valid.minus (ha : a.Valid z x) : a.minus.Valid z x := ha
theorem Valid.add (ha : a.Valid z x) (hb : b.Valid z x) : (a.add b).Valid z x := Nat.mul_pos ha hb
theorem Valid.sub (ha : a.Valid z x) (hb : b.Valid z x) : (a.sub b).Valid z x := ha.add hb.minus
theorem Valid.mul (ha : a.Valid z x) (hb : b.Valid z x) : (a.mul b).Valid z x := Nat.mul_pos ha hb

theorem valid_iteLt (i j : Expr v) (ha : a.Valid z x) (hb : b.Valid z x) :
    (iteLt i j a b).Valid z x := by
  change 0 < if i.eval z x < j.eval z x then a.den.eval z x else b.den.eval z x
  split <;> assumption

theorem Valid.inv (_ha : a.Valid z x) : a.inv.Valid z x := by
  change 0 < if a.neg.eval z x < a.pos.eval z x then a.pos.eval z x - a.neg.eval z x
    else if a.pos.eval z x < a.neg.eval z x then a.neg.eval z x - a.pos.eval z x else 1
  split
  · omega
  · split <;> omega

theorem eval_ofNat (i : Expr v) (z : Nat) (x : Bank v) :
    (ofNat i).eval z x = (i.eval z x : Rat) := by
  change ((i.eval z x : Rat) - 0) / 1 = _
  rw [Rat.div_def, show (1 : Rat)⁻¹ = 1 by decide +kernel]
  grind

theorem eval_zero (z : Nat) (x : Bank v) : zero.eval z x = 0 := eval_ofNat 0 z x
theorem eval_one (z : Nat) (x : Bank v) : one.eval z x = 1 := eval_ofNat 1 z x

theorem eval_iteLt (i j : Expr v) (a b : Q v) (z : Nat) (x : Bank v) :
    (iteLt i j a b).eval z x = if i.eval z x < j.eval z x then a.eval z x else b.eval z x := by
  by_cases h : i.eval z x < j.eval z x <;> simp only [eval, iteLt, Expr.eval, h, ite_true, ite_false]

theorem eval_minus (_ha : a.Valid z x) : a.minus.eval z x = -a.eval z x := by
  simp only [eval, minus, Rat.div_def]
  grind

theorem eval_add (ha : a.Valid z x) (hb : b.Valid z x) :
    (a.add b).eval z x = a.eval z x + b.eval z x := by
  have ea := Rat.mul_inv_cancel (a.den.eval z x : Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr ha))
  have eb := Rat.mul_inv_cancel (b.den.eval z x : Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr hb))
  let p := a.pos.eval z x
  let q := a.neg.eval z x
  let r := b.pos.eval z x
  let s := b.neg.eval z x
  let d := a.den.eval z x
  let e := b.den.eval z x
  change (((p*e + r*d : Nat) : Rat) - ((q*e + s*d : Nat) : Rat)) / ((d*e : Nat) : Rat) =
    ((p : Rat) - q) / d + ((r : Rat) - s) / e
  simp only [Rat.natCast_add, Rat.natCast_mul, Rat.div_def, Rat.inv_mul_rev]
  grind

theorem eval_sub (ha : a.Valid z x) (hb : b.Valid z x) :
    (a.sub b).eval z x = a.eval z x - b.eval z x := by
  rw [sub, eval_add ha hb.minus, eval_minus hb]
  grind

theorem eval_mul (_ha : a.Valid z x) (_hb : b.Valid z x) :
    (a.mul b).eval z x = a.eval z x * b.eval z x := by
  let p := a.pos.eval z x
  let q := a.neg.eval z x
  let r := b.pos.eval z x
  let s := b.neg.eval z x
  let d := a.den.eval z x
  let e := b.den.eval z x
  change (((p*r + q*s : Nat) : Rat) - ((q*r + p*s : Nat) : Rat)) / ((d*e : Nat) : Rat) =
    ((p : Rat) - q) / d * (((r : Rat) - s) / e)
  simp only [Rat.natCast_add, Rat.natCast_mul, Rat.div_def, Rat.inv_mul_rev]
  grind

private theorem cast_diff {i j : Nat} (h : j < i) : ((i-j : Nat) : Rat) = (i : Rat) - j := by
  have e := congrArg (fun u : Nat => (u : Rat)) (Nat.sub_add_cancel (Nat.le_of_lt h))
  rw [Rat.natCast_add] at e
  grind

theorem eval_inv (_ha : a.Valid z x) : a.inv.eval z x = (a.eval z x)⁻¹ := by
  rw [inv, eval_iteLt, eval_iteLt, eval_zero]
  let p := a.pos.eval z x
  let q := a.neg.eval z x
  let d := a.den.eval z x
  change (if q < p then ((d : Rat)-0) / ((p-q : Nat) : Rat)
    else if p < q then (0-(d : Rat)) / ((q-p : Nat) : Rat) else 0) = (((p : Rat) - q) / d)⁻¹
  rw [Rat.div_def ((p : Rat) - q), Rat.inv_mul_rev, Rat.inv_inv]
  split
  next h => rw [cast_diff h, Rat.div_def]; grind
  split
  next h =>
    rw [cast_diff h, Rat.div_def, show (q : Rat) - p = -1 * ((p : Rat) - q) by grind,
      Rat.inv_mul_rev, show (-1 : Rat)⁻¹ = -1 by decide +kernel]
    grind
  next => rw [show (p : Rat) - q = 0 by rw [show p = q by omega]; grind,
    show (0 : Rat)⁻¹ = 0 by decide +kernel, Rat.mul_zero]

#print axioms eval_add
#print axioms eval_inv

end CCV.SeedCursor.Q
