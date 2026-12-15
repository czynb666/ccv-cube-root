import CCV.RowCursor.Term

namespace CCV.RowCursor
open Registers IndexExpr

variable {v : Nat}

/-- A fixed segment shape with symbolic absolute parent addresses. -/
inductive RowPattern (v : Nat) where
  | src (b : Bool)
  | inv (a : Expr v)
  | avg (a b : Expr v)

namespace RowPattern

def render (z : Nat) (x : Bank v) : RowPattern v → Lift.Row Lift.Scalar.lang
  | .src b => .src b
  | .inv a => .un () (a.eval z x)
  | .avg a b => .bin () (a.eval z x) (b.eval z x)

private def digit (a i : Expr v) : Term v :=
  .iteLt (TreeCursor.Twig.digit a i) 1 (.lit false) (.lit true)

private theorem eval_digit (a i : Expr v) (z : Nat) (x : Bank v) :
    (digit a i).eval z x = .lit (Encoding.Extra.digit (a.eval z x) (i.eval z x)) := by
  rw [digit, Term.eval, TreeCursor.Twig.eval_digit]
  cases Encoding.Extra.digit (a.eval z x) (i.eval z x) <;> rfl

private def equal (a i : Expr v) : Term v :=
  .iteLt a i (.lit false) (.iteLt i a (.lit false) (.lit true))

private theorem eval_equal (a i : Expr v) (z : Nat) (x : Bank v) :
    (equal a i).eval z x = .lit (decide (a.eval z x = i.eval z x)) := by
  simp only [equal, Term.eval]
  split
  · rw [decide_eq_false (by omega)]
  split
  · rw [decide_eq_false (by omega)]
  · rw [decide_eq_true (by omega)]

private def first (j : Expr v) (a b : Bool) (rest : Term v) : Term v :=
  .iteLt j 1 (.lit a) (.iteLt j 2 (.lit b) rest)

private theorem eval_first (j : Expr v) (a b : Bool) (rest : Term v) (z : Nat) (x : Bank v) :
    (first j a b rest).eval z x =
      if j.eval z x = 0 then .lit a else if j.eval z x = 1 then .lit b else rest.eval z x := by
  change (if j.eval z x < 1 then Words.Expr.lit a else
    if j.eval z x < 2 then .lit b else rest.eval z x) = _
  cases j.eval z x with
  | zero => rfl
  | succ j => cases j <;> rfl

private def record (k j : Expr v) : RowPattern v → Term v
  | .src b => first j false (!b) (.lit false)
  | .inv a => first j true false (.iteLt j (2+k) (digit a (j-2)) (.lit false))
  | .avg a b => first j true true (.iteLt j (2+k) (digit a (j-2)) (digit b (j-(2+k))))

private def mask (M j : Expr v) : RowPattern v → Term v
  | .src b => first j b (!b) (.lit false)
  | .inv a => first j false false (.iteLt j (2+M) (equal a (j-2)) (.lit false))
  | .avg a b => first j false false (.iteLt j (2+M) (.lit false)
      (.iteLt j (2+M+M) (equal a (j-(2+M))) (equal b (j-(2+M+M)))))

def query (M q : Expr v) (r : RowPattern v) : Term v :=
  .iteLt q (Rows.stride M) (record (Rows.rounds M) q r) (mask M (q - Rows.stride M) r)

private theorem eval_add (a b : Expr v) (z : Nat) (x : Bank v) :
    (a+b).eval z x = a.eval z x + b.eval z x := rfl

private theorem eval_sub (a b : Expr v) (z : Nat) (x : Bank v) :
    (a-b).eval z x = a.eval z x - b.eval z x := rfl

private theorem eval_two (z : Nat) (x : Bank v) : (2 : Expr v).eval z x = 2 := rfl

theorem eval_query (M q : Expr v) (r : RowPattern v) (z : Nat) (x : Bank v) :
    (query M q r).eval z x = .lit (RowLayout.rowQuery (M.eval z x) (q.eval z x)
      (IntegerValue.program [r.render z x] 0)) := by
  cases r
  case' src b => cases b
  all_goals
    simp only [query, record, mask, eval_first, eval_digit, eval_equal, Term.eval,
      eval_add, eval_sub, eval_two, Rows.eval_rounds, Rows.eval_stride,
      RowLayout.rowQuery, RowLayout.recordBit, RowLayout.maskBit, render,
      IntegerValue.program, List.getElem?_cons_zero, SeriesDag.isPlus, SeriesDag.isMinus,
      SeriesDag.isInv, SeriesDag.isLhs, SeriesDag.isRhs, Bool.not_false, Bool.not_true,
      ite_self, apply_ite Words.Expr.lit]

end RowPattern

private def selectRow (M q off : Expr v) : List (RowPattern v) → Term v
  | [] => .lit false
  | r :: rs => .iteLt off 1 (r.query M q) (selectRow M q (off-1) rs)

private theorem eval_selectRow (M q off : Expr v) (rs : List (RowPattern v))
    (z : Nat) (x : Bank v) :
    (selectRow M q off rs).eval z x = .lit (decide (off.eval z x < rs.length) &&
      RowLayout.rowQuery (M.eval z x) (q.eval z x)
        (IntegerValue.program (rs.map (RowPattern.render z x)) (off.eval z x))) := by
  induction rs generalizing off with
  | nil => simp [selectRow, Term.eval]
  | cons r rs ih =>
    have h : (off-1).eval z x = off.eval z x - 1 := rfl
    rw [selectRow, Term.eval, RowPattern.eval_query, ih, h, List.map_cons, List.length_cons]
    cases off.eval z x with
    | zero => rfl
    | succ i =>
      simp [show (1 : Expr v).eval z x = 1 from rfl, IntegerValue.program]

def observeRow (k i M q : Nat) (rs : RowLayout.Rows.Segment) : Bool :=
  decide (k ≤ i) && decide (i-k < rs.length) &&
    RowLayout.rowQuery M q (IntegerValue.program rs (i-k))

/-- All tests here are index choices: even an out-of-range probe is one literal. -/
def probe (k i M q : Expr v) (rs : List (RowPattern v)) : Term v :=
  .iteLt i k (.lit false) (selectRow M q (i-k) rs)

theorem eval_probe (k i M q : Expr v) (rs : List (RowPattern v)) (z : Nat) (x : Bank v) :
    (probe k i M q rs).eval z x = .lit (observeRow (k.eval z x) (i.eval z x)
      (M.eval z x) (q.eval z x) (rs.map (RowPattern.render z x))) := by
  rw [probe, Term.eval, eval_selectRow, observeRow, List.length_map]
  split
  · rw [decide_eq_false (by omega)]; rfl
  · rw [decide_eq_true (show k.eval z x ≤ i.eval z x by omega)]; rfl

#print axioms RowPattern.eval_query
#print axioms eval_probe

end CCV.RowCursor
