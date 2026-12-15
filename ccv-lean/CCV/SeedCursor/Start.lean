import CCV.SeedCursor.Header
import CCV.RowCursor.Counter
import CCV.MixedInput.Counts

namespace CCV.SeedCursor
open Registers IndexExpr RowCursor

variable {v : Nat}

-- Keep both projections so the table reduces to the private one in MixedInput.Counts.
private def tagCost : Nat → Nat × Bool
  | 1 | 2 | 3 | 8 | 9 | 10 => (3, false)
  | 6 | 14 => (7, true)
  | 7 | 13 => (17, true)
  | 11 => (8, true)
  | 12 => (1, false)
  | 15 => (16, true)
  | _ => (0, false)

private def slotCount (t : Expr v) : Expr v :=
  .iteLt t 8
    (.iteLt t 4 (.iteLt t 1 0 3) (.iteLt t 6 0 (.iteLt t 7 7 17)))
    (.iteLt t 13 (.iteLt t 11 3 (.iteLt t 12 8 1))
      (.iteLt t 15 (.iteLt t 14 17 7) (.iteLt t 16 16 0)))

private theorem eval_slotCount (t : Expr v) (z : Nat) (x : Bank v) :
    (slotCount t).eval z x = (tagCost (t.eval z x)).1 := by
  simp only [slotCount, Expr.eval]
  generalize t.eval z x = i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | _+16 => rfl

private def occupied (m P N j : Expr v) : Term v :=
  Header.mux m (Header.scale m P N) ((N+5)*(j/17))
    (.iteLt (j%17).wk (slotCount (.var 0)) (.lit true) (.lit false))

private def occupiedTree (m P N j : Nat) : Words.Expr :=
  Encoding.Extra.Mixed.mux m (Encoding.Extra.Mixed.size m P N) ((N+5)*(j/17)) fun t =>
    .lit (decide (j%17 < (tagCost t).1))

private theorem eval_occupied (m P N j : Expr v) (z : Nat) (x : Bank v) :
    (occupied m P N j).eval z x =
      occupiedTree (m.eval z x) (P.eval z x) (N.eval z x) (j.eval z x) := by
  rw [occupied, Header.eval_mux, occupiedTree]
  refine congrArg (Encoding.Extra.Mixed.mux (m.eval z x)
    (Encoding.Extra.Mixed.size (m.eval z x) (P.eval z x) (N.eval z x))
    ((N.eval z x+5)*(j.eval z x/17))) (funext fun t => ?_)
  rw [Term.eval, Expr.eval_wk, eval_slotCount]
  change (if j.eval z x % 17 < (tagCost t).1 then Words.Expr.lit true else .lit false) = _
  split <;> simp_all

private def threshold (m P N r k : Nat) : Words.Expr :=
  Encoding.Counter.fits (Encoding.Extra.Mixed.size m P N + 4) (17*r) k (occupiedTree m P N)

private def startLE (m P N r k : Expr v) : Term v :=
  let s := Header.scale m P N
  Count.compare (s.log + 1 + 4) (Header.span s * 16) (17*r) k
    (occupied m.wk P.wk N.wk (.var 0))

private theorem eval_startLE (m P N r k : Expr v) (z : Nat) (x : Bank v) :
    (startLE m P N r k).eval z x = threshold (m.eval z x) (P.eval z x) (N.eval z x)
      (r.eval z x) (k.eval z x) := by
  let s := Header.scale m P N
  have hs : (Header.span s * 16).eval z x = 2 ^ (s.log + 1 + 4).eval z x := by
    change (Header.span s).eval z x * 2^4 = 2 ^ (Encoding.Extra.width (s.eval z x) + 4)
    rw [Header.eval_span, Nat.pow_add]
  rw [startLE, Count.eval_compare _ _ _ _ _ _ _ hs]
  simp only [eval_occupied, Expr.eval_wk]
  rfl

private theorem start_tree (m P N r k : Nat) :
    (if k < 1 then threshold m P N r 0 else
      Words.Expr.and (threshold m P N r k) (.not (threshold m P N r (k-1)))) =
        MixedInput.start m P N r k := by
  cases k <;> with_unfolding_all rfl

/-- The zero test selects just one counter tree. Positive indices use two
    adjacent thresholds, without any assumption on the prefix or the query. -/
def start (m P N r k : Expr v) : Term v :=
  .iteLt k 1 (startLE m P N r 0)
    (.and (startLE m P N r k) (.not (startLE m P N r (k-1))))

theorem eval_start (m P N r k : Expr v) (z : Nat) (x : Bank v) :
    (start m P N r k).eval z x = MixedInput.start (m.eval z x) (P.eval z x) (N.eval z x)
      (r.eval z x) (k.eval z x) := by
  simp only [start, Term.eval, eval_startLE]
  exact start_tree (m.eval z x) (P.eval z x) (N.eval z x) (r.eval z x) (k.eval z x)

#print axioms eval_start

end CCV.SeedCursor
