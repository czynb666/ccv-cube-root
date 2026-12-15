import CCV.PanelCursor.Base
import CCV.RowCursor.Counter

namespace CCV.PanelCursor
open Registers IndexExpr RowCursor Encoding.Extra
variable {v : Nat}

/-- Compile a fixed column of the tag table. The last entry also covers
    all larger tag values, including unused codes in the field mux. -/
def tagColumn (tag : Expr v) (f : Nat → Nat) : Nat → Expr v
  | 0 => .lit (f 0)
  | a+1 => .iteLt tag (.lit (a+1)) (tagColumn tag f a) (.lit (f (a+1)))

theorem eval_tagColumn (tag : Expr v) (f : Nat → Nat) (a z : Nat) (x : Bank v) :
    (tagColumn tag f a).eval z x = f (min (tag.eval z x) a) := by
  induction a with
  | zero => simp [tagColumn, Expr.eval]
  | succ a ih =>
    rw [tagColumn, Expr.eval, ih, Expr.eval, Expr.eval]
    split <;> exact congrArg f (by omega)

/-- The first field of each record is its tag, even for a permutation. -/
def tagMux (m n N i : Expr v) (body : Term (v+1)) : Term v :=
  mux m n N ((N+5)*i) body

theorem eval_tagMux (m n N i : Expr v) (body : Term (v+1)) (z : Nat) (x : Bank v) :
    (tagMux m n N i body).eval z x = Mixed.mux (m.eval z x)
      (Mixed.size (m.eval z x) (n.eval z x) (N.eval z x)) ((N.eval z x+5)*i.eval z x)
      (fun t => body.eval z (push t x)) := eval_mux m n N ((N+5)*i) body z x

-- This pattern matches the private table under `MixedInput.paid` and `start`.
private def tagCost : Nat → Nat × Bool
  | 1 | 2 | 3 | 8 | 9 | 10 => (3, false)
  | 6 | 14 => (7, true)
  | 7 | 13 => (17, true)
  | 11 => (8, true)
  | 12 => (1, false)
  | 15 => (16, true)
  | _ => (0, false)

private theorem tagCost_min (t : Nat) : tagCost (min t 16) = tagCost t := by
  rcases Nat.le_total t 16 with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, ← Nat.sub_add_cancel h]
    rfl

private def fee (tag : Expr v) : Term v :=
  .iteLt (tagColumn tag (fun a => (tagCost a).2.toNat) 16) 1 (.lit false) (.lit true)

private theorem eval_fee (tag : Expr v) (z : Nat) (x : Bank v) :
    (fee tag).eval z x = .lit (tagCost (tag.eval z x)).2 := by
  rw [fee, Term.eval, eval_tagColumn, tagCost_min]
  cases (tagCost (tag.eval z x)).2 <;> rfl

private def inBlock (j tag : Expr v) : Term v :=
  .iteLt (j % 17) (tagColumn tag (fun a => (tagCost a).1) 16) (.lit true) (.lit false)

private theorem eval_inBlock (j tag : Expr v) (z : Nat) (x : Bank v) :
    (inBlock j tag).eval z x = .lit (decide (j.eval z x % 17 < (tagCost (tag.eval z x)).1)) := by
  rw [inBlock, Term.eval, eval_tagColumn, tagCost_min]
  change (if j.eval z x % 17 < (tagCost (tag.eval z x)).1 then Words.Expr.lit true else .lit false) = _
  split <;> simp_all

private def exactly (h span len k : Expr v) (body : Term (v+1)) : Term v :=
  let test := fun b => Count.compare h span len b body
  .iteLt k 1 (test 0) (.and (test k) (.not (test (k-1))))

private def exactTree (h len k : Nat) (f : Nat → Words.Expr) : Words.Expr :=
  match k with
  | 0 => Encoding.Counter.fits h len 0 f
  | k+1 => .and (Encoding.Counter.fits h len (k+1) f) (.not (Encoding.Counter.fits h len k f))

private theorem eval_exactly (h span len k : Expr v) (body : Term (v+1)) (z : Nat) (x : Bank v)
    (hs : span.eval z x = 2 ^ h.eval z x) :
    (exactly h span len k body).eval z x = exactTree (h.eval z x) (len.eval z x) (k.eval z x)
      (fun j => body.eval z (push j x)) := by
  simp only [exactly, Term.eval, Count.eval_compare h span _ _ _ z x hs]
  change (if k.eval z x < 1 then Encoding.Counter.fits _ _ 0 _ else Words.Expr.and
    (Encoding.Counter.fits _ _ (k.eval z x) _) (.not (Encoding.Counter.fits _ _ (k.eval z x - 1) _))) = _
  cases k.eval z x <;> rfl

def paid (m n N i k : Expr v) : Term v :=
  exactly (bits m n N) (span m n N) i k
    (tagMux m.wk n.wk N.wk (.var 0) (fee (.var 0)))

theorem eval_paid (m n N i k : Expr v) (z : Nat) (x : Bank v) :
    (paid m n N i k).eval z x = MixedInput.paid (m.eval z x) (n.eval z x) (N.eval z x)
      (i.eval z x) (k.eval z x) := by
  rw [paid, eval_exactly _ _ _ _ _ _ _ (by rw [eval_span, eval_bits])]
  simp only [eval_bits, eval_tagMux, eval_fee, Expr.eval_wk]
  with_unfolding_all rfl

/-- The counter binds a position in a block of 17. The inner mux pushes
    the tag, leaving that position in register one. -/
def start (m n N i k : Expr v) : Term v :=
  exactly (bits m n N + 4) (span m n N * 16) (17*i) k
    (tagMux m.wk n.wk N.wk (.var 0 / 17) (inBlock (.var 1) (.var 0)))

theorem eval_start (m n N i k : Expr v) (z : Nat) (x : Bank v) :
    (start m n N i k).eval z x = MixedInput.start (m.eval z x) (n.eval z x) (N.eval z x)
      (i.eval z x) (k.eval z x) := by
  have hs : (span m n N * 16).eval z x = 2 ^ (bits m n N + 4).eval z x := by
    change (span m n N).eval z x * 2^4 = 2 ^ ((bits m n N).eval z x + 4)
    rw [eval_span, eval_bits, Nat.pow_add]
  rw [start, eval_exactly _ _ _ _ _ _ _ hs]
  simp only [eval_tagMux, eval_inBlock, Expr.eval_wk]
  with_unfolding_all rfl

#print axioms eval_paid
#print axioms eval_start

end CCV.PanelCursor
