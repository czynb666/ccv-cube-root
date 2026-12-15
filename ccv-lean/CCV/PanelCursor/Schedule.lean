import CCV.PanelCursor.Display

namespace CCV.PanelCursor
open Registers IndexExpr
open RowCursor (Term)
variable {v : Nat}

def routed (m n N t q j : Expr v) : Term v :=
  let used := usedBit m n N q
  let via := relay m n N (q/2) (q%2)
  .iteLt j 1 used <|
  .iteLt j 2 (via (display m.wk n.wk N.wk t.wk (.var 0) 2)) <|
  .iteLt j 3 (sourceBit m n N (q/2)) <|
  .iteLt j 4 (.and (display m n N t q 2) (.not used))
    (via (digits m.wk n.wk N.wk t.wk (.var 0) (j-4).wk))

private theorem eval_lift (e : Expr v) (z p : Nat) (x : Bank v) :
    e.wk.eval z (push p x) = e.eval z x := e.eval_wk _ _

theorem eval_routed (m n N t q j : Expr v) (z : Nat) (x : Bank v) :
    (routed m n N t q j).eval z x = MixedInput.routed (m.eval z x) (n.eval z x) (N.eval z x)
      (MixedInput.prev (m.eval z x) (n.eval z x) (N.eval z x) (t.eval z x))
      (q.eval z x) (j.eval z x) := by
  simp only [routed, Term.eval, eval_usedBit, eval_relay, eval_display, eval_sourceBit,
    eval_digits, eval_lift, show (j-4).eval z x = j.eval z x - 4 from rfl]
  rcases j.eval z x with _ | _ | _ | _ | k <;> rfl

def frame (m n N t i j : Expr v) : Term v :=
  .iteLt i (4*n+3) (display m n N t i j) <|
  .iteLt i (8*n+5) (digits m n N t (i-(4*n+3)) j) (routed m n N t (i-(8*n+5)) j)

theorem eval_frame (m n N t i j : Expr v) (z : Nat) (x : Bank v) :
    (frame m n N t i j).eval z x = MixedInput.frame (m.eval z x) (n.eval z x) (N.eval z x)
      (MixedInput.prev (m.eval z x) (n.eval z x) (N.eval z x) (t.eval z x))
      (i.eval z x) (j.eval z x) := by
  simp only [frame, Term.eval, eval_display, eval_digits, eval_routed]
  rfl

/-- `t` numbers the physical layer. The doubling tree reads logical layer
    `t-1`; the panel always reads the final doubling result. -/
def schedule (m n N t i j : Expr v) : Term v :=
  .iteLt n 1 (emptyCell N i j) <|
  .iteLt t 1 (seed m n N i j) <|
  .iteLt t (bits m n N + 1) (compose m n N (t-1) i j) (frame m n N (bits m n N) i j)

theorem eval_schedule (m n N t i j : Expr v) (z : Nat) (x : Bank v) :
    (schedule m n N t i j).eval z x = MixedInput.schedule (m.eval z x) (n.eval z x)
      (N.eval z x) (t.eval z x) (i.eval z x) (j.eval z x) := by
  simp only [schedule, Term.eval, eval_emptyCell, eval_seed, eval_compose, eval_frame,
    show (1 : Expr v).eval z x = 1 from rfl,
    show (bits m n N + 1).eval z x = (bits m n N).eval z x + 1 from rfl,
    Nat.lt_one_iff, show t.eval z x < (bits m n N).eval z x + 1 ↔
      t.eval z x ≤ (bits m n N).eval z x from Nat.lt_succ_iff]
  rfl

#print axioms eval_routed
#print axioms eval_frame
#print axioms eval_schedule
end CCV.PanelCursor
