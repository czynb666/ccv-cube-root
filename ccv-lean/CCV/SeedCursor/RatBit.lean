import CCV.SeedCursor.Quotient
import CCV.SeedCursor.RatGcd
import CCV.MuxCursor.Bit

namespace CCV.SeedCursor.Q
open Registers IndexExpr TreeCursor

variable {v : Nat}

private theorem nat_bit (m s j : Nat) :
    (if j < s then (Encoding.Extra.digit m j).toNat else 0) =
      ((BitVec.ofInt s (m : Int)).getLsbD j).toNat := by
  rw [MuxCursor.Bit.digit_testBit, BitVec.ofInt_natCast, BitVec.getLsbD_ofNat]
  by_cases h : j < s <;> simp [h]

private theorem neg_bit {m : Nat} (hm : 0 < m) (s j : Nat) :
    (if j < s then 1 - (Encoding.Extra.digit (m-1) j).toNat else 0) =
      ((BitVec.ofInt s (-(m : Int))).getLsbD j).toNat := by
  cases m with
  | zero => omega
  | succ m =>
    rw [Nat.succ_sub_one, MuxCursor.Bit.digit_testBit, BitVec.ofInt_neg, BitVec.ofInt_natCast,
      BitVec.ofNat_add, BitVec.neg_eq_not_add, BitVec.not_add_one, BitVec.sub_add_cancel,
      BitVec.getLsbD_not, BitVec.getLsbD_ofNat]
    by_cases h : j < s <;> cases m.testBit j <;> simp [h]

private theorem reduced_bit (p n d s j : Nat) (hd : 0 < d) :
    let a := ((p : Int) - n).natAbs
    let g := d.gcd a
    (if j < s then
      if p < n then 1 - (Encoding.Extra.digit (a/g - 1) j).toNat
      else (Encoding.Extra.digit (a/g) j).toNat
    else 0) = ((BitVec.ofInt s (((p : Int) - n) / g)).getLsbD j).toNat := by
  intro a g
  by_cases hn : p < n
  · have ha : 0 < a := by unfold a; omega
    have hg : g ∣ a := Nat.gcd_dvd_right _ _
    have hm : 0 < a/g := Nat.div_pos (Nat.le_of_dvd ha hg) (Nat.gcd_pos_of_pos_left a hd)
    rw [ite_eq_left hn, show (p : Int) - n = -(a : Int) by unfold a; omega,
      Int.neg_ediv_of_dvd (Int.natCast_dvd_natCast.mpr hg), ← Int.natCast_ediv]
    exact neg_bit hm s j
  · rw [ite_eq_right hn, show (p : Int) - n = (a : Int) by unfold a; omega, ← Int.natCast_ediv]
    exact nat_bit _ s j

private def magnitude (e : Q v) : Expr v := (e.pos - e.neg) + (e.neg - e.pos)

private theorem eval_magnitude (e : Q v) (z : Nat) (x : Bank v) :
    e.magnitude.eval z x = ((e.pos.eval z x : Int) - e.neg.eval z x).natAbs := by
  change (e.pos.eval z x - e.neg.eval z x) + (e.neg.eval z x - e.pos.eval z x) = _
  omega

private theorem eval_mkRat (e : Q v) (z : Nat) (x : Bank v) :
    e.eval z x = mkRat ((e.pos.eval z x : Int) - e.neg.eval z x) (e.den.eval z x) := by
  rw [eval, ← Rat.divInt_ofNat, Rat.divInt_eq_div, Rat.intCast_sub]
  simp only [Rat.intCast_natCast]

private def normalizedBit (d : Bool) (s j : Expr v) (e : Q v) : Expr v :=
  let g := gcdExpr e.den e.magnitude
  if d then Twig.digit (e.den / g) j else
    let m := e.magnitude / g
    .iteLt j s (.iteLt e.pos e.neg (1 - Twig.digit (m-1) j) (Twig.digit m j)) 0

/-- `true` selects the reduced denominator. The numerator uses the low `s`
    bits of the signed quotient, complementing `m - 1` for a negative value.
    A zero divisor represents `0/1`, as in `Rat` division. -/
def bit (d : Bool) (s j : Expr v) (e : Q v) : Expr v :=
  .iteLt e.den 1 (if d then Twig.digit 1 j else 0) (normalizedBit d s j e)

theorem eval_bit (d : Bool) (s j : Expr v) (e : Q v) (z : Nat) (x : Bank v) (h : e.Valid z x) :
    (bit d s j e).eval z x =
      if d then (Encoding.Extra.digit (e.eval z x).den (j.eval z x)).toNat
      else ((BitVec.ofInt (s.eval z x) (e.eval z x).num).getLsbD (j.eval z x)).toNat := by
  rw [bit, Expr.eval, show (1 : Expr v).eval z x = 1 from rfl,
    ite_eq_right (show ¬ e.den.eval z x < 1 from Nat.not_lt.mpr h), eval_mkRat]
  let g := gcdExpr e.den e.magnitude
  have hg : g.eval z x = (e.den.eval z x).gcd ((e.pos.eval z x : Int) - e.neg.eval z x).natAbs := by
    rw [eval_gcdExpr _ _ _ _ h, eval_magnitude]
  cases d with
  | true =>
    simp only [normalizedBit, ite_true, Twig.eval_digit, Rat.den_mkRat, ite_eq_right (Nat.ne_of_gt h)]
    have hd : (e.den / g).eval z x = e.den.eval z x / g.eval z x := rfl
    rw [hd, hg]
  | false =>
    let m := e.magnitude / g
    simp only [normalizedBit, Bool.false_eq_true, ite_false, Rat.num_mkRat,
      ite_eq_right (Nat.ne_of_gt h)]
    change (if j.eval z x < s.eval z x then
      if e.pos.eval z x < e.neg.eval z x then 1 - (Twig.digit (m-1) j).eval z x
      else (Twig.digit m j).eval z x
    else 0) = _
    rw [Twig.eval_digit, Twig.eval_digit, show (m-1).eval z x = m.eval z x - 1 from rfl,
      show m.eval z x = e.magnitude.eval z x / g.eval z x from rfl, eval_magnitude, hg]
    exact reduced_bit _ _ _ _ _ h

theorem eval_bit_total (d : Bool) (s j : Expr v) (e : Q v) (z : Nat) (x : Bank v) :
    (bit d s j e).eval z x =
      if d then (Encoding.Extra.digit (e.eval z x).den (j.eval z x)).toNat
      else ((BitVec.ofInt (s.eval z x) (e.eval z x).num).getLsbD (j.eval z x)).toNat := by
  by_cases h : e.Valid z x
  · exact eval_bit d s j e z x h
  have hd : e.den.eval z x = 0 := Nat.eq_zero_of_not_pos h
  have hz : e.eval z x = 0 := by rw [eval_mkRat, hd]; rfl
  rw [bit, Expr.eval, hd, show (1 : Expr v).eval z x = 1 from rfl,
    ite_eq_left Nat.zero_lt_one, hz]
  cases d with
  | true => exact Twig.eval_digit 1 j z x
  | false =>
    change 0 = ((BitVec.ofInt (s.eval z x) ((0 : Nat) : Int)).getLsbD (j.eval z x)).toNat
    rw [BitVec.ofInt_natCast, BitVec.getLsbD_ofNat]
    simp

#print axioms eval_bit
#print axioms eval_bit_total

end CCV.SeedCursor.Q
