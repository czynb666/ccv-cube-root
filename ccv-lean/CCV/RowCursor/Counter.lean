import CCV.RowCursor.CounterColumns

namespace CCV.RowCursor
open Registers IndexExpr

variable {v : Nat}

namespace Count
open Encoding

/-- Insert an operand address under the locally bound leaf index. -/
private def under (body : Term (v+1)) : Term (v+2) :=
  body.subst (Fin.cases (.var 0) (fun j => .var j.succ.succ))

private theorem eval_under (body : Term (v+1)) (z : Nat) (x : Bank v) (k i : Nat) :
    (under body).eval z (push i (push k x)) = body.eval z (push i x) := by
  rw [under, Term.eval_subst]
  refine congrArg (fun y => body.eval z y) (funext fun j => ?_)
  cases j using Fin.cases <;> rfl

private theorem eval_shift (a : Expr v) (z : Nat) (x : Bank v) (k : Nat) :
    a.wk.eval z (push k x) = a.eval z x := a.eval_wk z (push k x)

private def component (h s n : Expr v) (body : Term (v+1)) : Term (v+1) :=
  columns h.wk s.wk n.wk (.var 0) (under body)

private theorem eval_component (h s n : Expr v) (body : Term (v+1)) (z : Nat) (x : Bank v)
    (hs : s.eval z x = 2 ^ h.eval z x) (k : Nat) :
    let t := Counter.tree (h.eval z x) (n.eval z x) (fun i => body.eval z (push i x))
    (component h s n body).eval z (push k x) =
      if k % 2 = 0 then t.1 (k / 2) else t.2 (k / 2) := by
  rw [component, eval_columns _ _ _ _ _ _ _ (by rw [eval_shift, eval_shift, hs])]
  simp only [eval_shift, eval_under]
  rfl

private def sumBit (h s n i : Expr v) (body : Term (v+1)) : Term v :=
  carry false h s i (component h s n body)

private theorem eval_sumBit (h s n i : Expr v) (body : Term (v+1)) (z : Nat) (x : Bank v)
    (hs : s.eval z x = 2 ^ h.eval z x) :
    (sumBit h s n i body).eval z x = Counter.sumBits (h.eval z x) (n.eval z x)
      (fun j => body.eval z (push j x)) (i.eval z x) := by
  let t := Counter.tree (h.eval z x) (n.eval z x) (fun j => body.eval z (push j x))
  refine eval_carry false h s i (component h s n body) z x hs t.1 t.2 ?_ ?_
  · intro j
    rw [eval_component _ _ _ _ _ _ hs, ite_eq_left (by omega), show 2*j/2 = j by omega]
  · intro j
    rw [eval_component _ _ _ _ _ _ hs, ite_eq_right (by omega), show (2*j+1)/2 = j by omega]

/-- In the comparison, even requests count the limit prefix, odd requests
    count the input. Both pass through the very same sum and column rules. -/
private def samples (limit : Expr v) (body : Term (v+1)) : Term (v+2) :=
  .iteLt (.var 1 % 2) 1 (.iteLt (.var 0) limit.wk.wk (.lit true) (.lit false)) (under body)

private theorem eval_samples (limit : Expr v) (body : Term (v+1)) (z : Nat) (x : Bank v)
    (k i : Nat) :
    (samples limit body).eval z (push i (push k x)) =
      if k % 2 = 0 then .lit (decide (i < limit.eval z x)) else body.eval z (push i x) := by
  rw [samples, Term.eval, Term.eval, eval_shift, eval_shift, eval_under]
  change (if k % 2 < 1 then
    (if i < limit.eval z x then Words.Expr.lit true else .lit false) else body.eval z (push i x)) = _
  by_cases hi : i < limit.eval z x <;> simp [Nat.lt_one_iff, hi]

private def operand (h s n limit : Expr v) (body : Term (v+1)) : Term (v+1) :=
  sumBit h.wk s.wk n.wk (.var 0 / 2) (samples limit body)

private theorem eval_operand (h s n limit : Expr v) (body : Term (v+1)) (z : Nat) (x : Bank v)
    (hs : s.eval z x = 2 ^ h.eval z x) (k : Nat) :
    (operand h s n limit body).eval z (push k x) = Counter.sumBits (h.eval z x) (n.eval z x)
      (if k % 2 = 0 then fun j => .lit (decide (j < limit.eval z x))
       else fun j => body.eval z (push j x)) (k/2) := by
  rw [operand, eval_sumBit _ _ _ _ _ _ _ (by rw [eval_shift, eval_shift, hs])]
  simp only [eval_shift, eval_samples]
  by_cases hk : k % 2 = 0 <;> simp only [hk, ite_true, ite_false] <;> rfl

def compare (h s n limit : Expr v) (body : Term (v+1)) : Term v :=
  carry true h s (h+1) (operand h s n limit body)

theorem eval_compare (h s n limit : Expr v) (body : Term (v+1)) (z : Nat) (x : Bank v)
    (hs : s.eval z x = 2 ^ h.eval z x) :
    (compare h s n limit body).eval z x = Counter.fits (h.eval z x) (n.eval z x)
      (limit.eval z x) (fun i => body.eval z (push i x)) := by
  refine eval_carry true h s (h+1) (operand h s n limit body) z x hs
    (Counter.sumBits (h.eval z x) (n.eval z x) (fun j => .lit (decide (j < limit.eval z x))))
    (Counter.sumBits (h.eval z x) (n.eval z x) (fun j => body.eval z (push j x))) ?_ ?_
  · intro j
    rw [eval_operand _ _ _ _ _ _ _ hs, ite_eq_left (by omega), show 2*j/2 = j by omega]
  · intro j
    rw [eval_operand _ _ _ _ _ _ _ hs, ite_eq_right (by omega), show (2*j+1)/2 = j by omega]

end Count

def fits (w n m : Expr v) (d : Nat) (len limit : Expr v) (body : Term (v+1)) : Term v :=
  Count.compare (Rows.height w n m + .lit d) ((Rows.scale w n m).top * 2 * .lit (2^d))
    len limit body

theorem eval_fits (w n m : Expr v) (d : Nat) (len limit : Expr v) (body : Term (v+1))
    (z : Nat) (x : Bank v) :
    (fits w n m d len limit body).eval z x =
      Encoding.Counter.fits (Encoding.height (w.eval z x) (n.eval z x) (m.eval z x) + d)
        (len.eval z x) (limit.eval z x) (fun i => body.eval z (push i x)) := by
  unfold fits
  apply Count.eval_compare
  change 2 ^ ((Rows.scale w n m).eval z x).log2 * 2 * 2^d =
    2 ^ (((Rows.scale w n m).eval z x).log2 + 1 + d)
  rw [Nat.pow_add 2 (_+1) d, Nat.pow_succ]

#print axioms eval_fits

end CCV.RowCursor
