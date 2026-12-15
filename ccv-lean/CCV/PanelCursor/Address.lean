import CCV.PanelCursor.Counts

namespace CCV.PanelCursor
open Registers IndexExpr RowCursor
variable {v : Nat}

private def encodeOffset : Option Nat → Nat
  | none => 0
  | some d => d + 1

private theorem offset_min (p tag : Nat) :
    MixedInput.addressOffset p (min tag 16) = MixedInput.addressOffset p tag := by
  rcases Nat.le_total tag 16 with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, ← Nat.sub_add_cancel h]
    rfl

private theorem offset_side (p tag : Nat) :
    (if p % 2 < 1 then MixedInput.addressOffset 0 tag else MixedInput.addressOffset 1 tag) =
      MixedInput.addressOffset p tag := by
  by_cases h : p % 2 = 0 <;>
    simp only [Nat.lt_one_iff, h, ite_true, ite_false, MixedInput.addressOffset.eq_def] <;> rfl

/-- Code zero is absent; offset zero is a present root with code one. -/
private def offsetCode (p tag : Expr v) : Expr v :=
  let col := fun side => tagColumn tag (fun a => encodeOffset (MixedInput.addressOffset side a)) 16
  .iteLt (p % 2) 1 (col 0) (col 1)

private theorem eval_offsetCode (p tag : Expr v) (z : Nat) (x : Bank v) :
    (offsetCode p tag).eval z x =
      encodeOffset (MixedInput.addressOffset (p.eval z x) (tag.eval z x)) := by
  simp only [offsetCode, Expr.eval, eval_tagColumn, offset_min]
  rw [← offset_side (p.eval z x) (tag.eval z x)]
  change (if p.eval z x % 2 < 1 then _ else _) = _
  split <;> rfl

private def atRoot (m n N q r tag : Expr v) : Term v :=
  let code := offsetCode q tag
  let d := code - 1
  .iteLt code 1 (.lit false) (.iteLt r d (.lit false) (start m n N (q/2) (r-d)))

private def atOffsetTree (m n N i r : Nat) : Option Nat → Words.Expr
  | none => .lit false
  | some d => if d ≤ r then MixedInput.start m n N i (r-d) else .lit false

private theorem eval_atRoot (m n N q r tag : Expr v) (z : Nat) (x : Bank v) :
    (atRoot m n N q r tag).eval z x = atOffsetTree (m.eval z x) (n.eval z x) (N.eval z x)
      (q.eval z x / 2) (r.eval z x) (MixedInput.addressOffset (q.eval z x) (tag.eval z x)) := by
  simp only [atRoot, Term.eval, eval_start,
    show ∀ a b : Expr v, (a-b).eval z x = a.eval z x - b.eval z x from fun _ _ => rfl,
    show (q/2).eval z x = q.eval z x / 2 from rfl, eval_offsetCode]
  cases MixedInput.addressOffset (q.eval z x) (tag.eval z x) with
  | none => rfl
  | some d =>
    by_cases h : d ≤ r.eval z x
    · simp [encodeOffset, atOffsetTree, h, Nat.not_lt.mpr h, Expr.eval]
    · simp [encodeOffset, atOffsetTree, h, Nat.lt_of_not_ge h, Expr.eval]

private def direct (m n N q r : Expr v) : Term v :=
  isolate m n N (tagMux m n N (q/2) (atRoot m.wk n.wk N.wk q.wk r.wk (.var 0)))

/-- Keep the previous-layer wire outside the clip on the tag and start tests. -/
def address (m n N t p r : Expr v) : Term v :=
  .any (2*n) (.and (prev m.wk n.wk N.wk t.wk p.wk (.var 0))
    (direct m.wk n.wk N.wk (.var 0) r.wk))

theorem eval_address (m n N t p r : Expr v) (z : Nat) (x : Bank v) :
    (address m n N t p r).eval z x = MixedInput.address MixedInput.start
      (m.eval z x) (n.eval z x) (N.eval z x)
      (MixedInput.prev (m.eval z x) (n.eval z x) (N.eval z x) (t.eval z x))
      (p.eval z x) (r.eval z x) := by
  simp only [address, Term.eval_any, Term.eval, eval_prev, direct, eval_isolate,
    eval_tagMux, eval_atRoot, Expr.eval_wk]
  with_unfolding_all rfl

#print axioms eval_address

end CCV.PanelCursor
