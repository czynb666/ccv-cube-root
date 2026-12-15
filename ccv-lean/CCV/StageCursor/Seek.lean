import CCV.StageCursor.Layout

namespace CCV.StageCursor
open SeriesDag.Dynamic IndexExpr

private def completed (m B q h : Nat) :=
  total (fun j => if q < iterateN m B (j+1) then 0 else 1) h

private theorem past {m B q h : Nat} (he : iterateN m B h ≤ q) : completed m B q h = h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change completed m B q h + (if q < iterateN m B (h+1) then 0 else 1) = _
    rw [ite_eq_right (Nat.not_lt.mpr he),ih (Nat.le_trans (prefix_mono (Nat.le_succ h)) he)]

private theorem inside {m B q h : Nat} (lo : Mantissa.startN B ≤ q) (hi : q < iterateN m B h) :
    let j := completed m B q h
    j < h ∧ iterateN m B j ≤ q ∧ q < iterateN m B (j+1) := by
  induction h with
  | zero => exact False.elim (Nat.not_lt_of_ge lo hi)
  | succ h ih =>
    have he : completed m B q (h+1) = completed m B q h := by
      change completed m B q h + (if q < iterateN m B (h+1) then 0 else 1) = _
      rw [ite_eq_left hi,Nat.add_zero]
    rw [he]
    by_cases hx : q < iterateN m B h
    · exact ⟨Nat.lt_succ_of_lt (ih hx).1,(ih hx).2⟩
    · have hy := Nat.le_of_not_lt hx
      rw [past hy]
      exact ⟨Nat.lt_succ_self _,hy,hi⟩

variable {v : Nat}

def offset (m B h : Expr v) := (Sizes.iterate (.ofExpr m) (.ofExpr B) (.ofExpr h)).term

theorem eval_offset (m B h : Expr v) (z : Nat) (x : Registers.Bank v) :
    (offset m B h).eval z x = iterateN (m.eval z x) (B.eval z x) (h.eval z x) :=
  (Sizes.iterate (.ofExpr m) (.ofExpr B) (.ofExpr h)).spec z x

/-- The width of a step can grow with its index. Count full steps by
    comparing against their right endpoints, not by dividing by one stride. -/
def seek (m B q h : Expr v) : Expr v :=
  .sum h (.iteLt q.wk (offset m.wk B.wk (.var 0 + 1)) 0 1)

theorem seek_spec (m B q h : Expr v) (z : Nat) (x : Registers.Bank v)
    (lo : Mantissa.startN (B.eval z x) ≤ q.eval z x)
    (hi : q.eval z x < iterateN (m.eval z x) (B.eval z x) (h.eval z x)) :
    let j := (seek m B q h).eval z x
    j < h.eval z x ∧ iterateN (m.eval z x) (B.eval z x) j ≤ q.eval z x ∧
    q.eval z x < iterateN (m.eval z x) (B.eval z x) (j+1) := by
  have hbody (j : Nat) :
      (Expr.iteLt q.wk (offset m.wk B.wk (.var 0 + 1)) 0 1).eval z (push j x) =
        (if q.eval z x < iterateN (m.eval z x) (B.eval z x) (j+1) then 0 else 1) := by
    rw [Expr.eval,eval_offset,Expr.eval_wk,Expr.eval_wk,Expr.eval_wk]
    rfl
  rw [seek,Expr.eval,funext hbody]
  exact inside lo hi

#print axioms eval_offset
#print axioms seek_spec

end CCV.StageCursor
