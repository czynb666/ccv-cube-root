import CCV.SeedCursor.Candidate
import CCV.SeedCursor.Start
import CCV.MixedBoot.Base

namespace CCV.SeedCursor
open IndexExpr Registers MixedSchedule RowCursor

variable {v a k : Nat}

private def reduceTree (f : Fin k → Words.Expr) :=
  Encoding.anyTree k fun t => if h : t < k then f ⟨t,h⟩ else .lit false

private def reduce (n : Expr v) (body : Term (v+1)) : Term v :=
  .any n (.iteLt (.var 0) n.wk body (.lit false))

private theorem eval_reduce (n : Expr v) (body : Term (v+1)) (z : Nat) (x : Bank v)
    (f : Fin k → Words.Expr) (hk : n.eval z x = k)
    (h : ∀ t : Fin k, body.eval z (push t.val x) = f t) :
    (reduce n body).eval z x = reduceTree f := by
  rw [reduce, Term.eval_any, hk, reduceTree]
  apply congrArg (Encoding.anyTree k)
  funext t
  rw [Term.eval, Expr.eval_wk]
  change (if t < n.eval z x then body.eval z (push t x) else Words.Expr.lit false) = _
  rw [hk]
  split
  next ht => exact h ⟨_,ht⟩
  next => rfl

private def address (m P N I r R : Expr v) : Term v :=
  .and (.iteLt I R (.lit false) (.lit true)) (start m P N r (I-R))

private theorem eval_address (m P N I r R : Expr v) (z : Nat) (x : Bank v)
    (i : Fin (pad (P.eval z x))) (u : Fin (P.eval z x)) (l : Fin 17)
    (hi : I.eval z x = i.val) (hu : r.eval z x = u.val) (hl : R.eval z x = l.val) :
    (address m P N I r R).eval z x = Boot.addressExpr (m.eval z x) (N.eval z x) i u l := by
  rw [address, Term.eval, Term.eval, eval_start, Boot.addressExpr,
    show (I-R).eval z x = I.eval z x - R.eval z x from rfl, hi, hu, hl]
  split
  · rw [decide_eq_false (by omega)]; rfl
  · rw [decide_eq_true (by omega)]; rfl

def gather (d : Bool) (m P N I C s j : Expr v) : Term v :=
  reduce P <| reduce 17 <|
    .and (address m.wk.wk P.wk.wk N.wk.wk I.wk.wk (.var 1) (.var 0))
      (localBit d m.wk.wk P.wk.wk N.wk.wk (.var 1) (.var 0) C.wk.wk s.wk.wk j.wk.wk)

private theorem eval_wk2 (e : Expr v) (z : Nat) (x : Bank v) (r l : Nat) :
    e.wk.wk.eval z (push l (push r x)) = e.eval z x := by
  rw [Expr.eval_wk, Expr.eval_wk]; rfl

theorem eval_gather (d : Bool) (m P N I C s j : Expr v) (z : Nat) (x : Bank v)
    (hn : 3 ≤ a+1) (i : Fin (pad (P.eval z x))) (c : Fin (a+1))
    (hN : N.eval z x = a+1) (hi : I.eval z x = i.val) (hc : C.eval z x = c.val) :
    (gather d m P N I C s j).eval z x = Boot.gather hn (m.eval z x) i
      (fun w => test d (s.eval z x) (j.eval z x) c none ^^ test d (s.eval z x) (j.eval z x) c w) := by
  let f := test d (s.eval z x) (j.eval z x) c
  let g : Fin (P.eval z x) → Fin 17 → Words.Expr := fun u l =>
    .and (Boot.addressExpr (m.eval z x) (a+1) i u l)
      (Boot.localExpr hn (m.eval z x) u l fun w => f none ^^ f w)
  unfold gather
  refine eval_reduce P _ z x (fun u => reduceTree (g u)) rfl ?_
  intro u
  refine eval_reduce 17 _ z _ (g u) rfl ?_
  intro l
  have hp := eval_wk2 P z x u.val l.val
  have he := eval_wk2 N z x u.val l.val
  let z' := push l.val (push u.val x)
  let U : Fin (P.wk.wk.eval z z') := ⟨u.val, by unfold z'; rw [hp]; exact u.isLt⟩
  let V : Fin (pad (P.wk.wk.eval z z')) := ⟨i.val, by unfold z'; rw [hp]; exact i.isLt⟩
  rw [Term.eval, eval_address _ _ _ _ _ _ z z' V U l ((eval_wk2 I z x _ _).trans hi) rfl rfl,
    eval_localBit _ _ _ _ _ _ _ _ _ z z' hn c U l (he.trans hN) ((eval_wk2 C z x _ _).trans hc) rfl rfl]
  simp only [Boot.addressExpr, Boot.localExpr, g, U, V, z', eval_wk2, hN]
  rfl

def field (d : Bool) (m P N I C s j : Expr v) : Term v :=
  .xor (.iteLt (Q.bit d s j Q.zero) 1 (.lit false) (.lit true)) (gather d m P N I C s j)

theorem eval_field (d : Bool) (m P N I C s j : Expr v) (z : Nat) (x : Bank v)
    (hn : 3 ≤ a+1) (i : Fin (pad (P.eval z x))) (c : Fin (a+1))
    (hN : N.eval z x = a+1) (hi : I.eval z x = i.val) (hc : C.eval z x = c.val) :
    Encoding.Circuit.clip (MixedInput.inputs (m.eval z x) (P.eval z x) (a+1))
      ((field d m P N I C s j).eval z x) = Boot.field hn (m.eval z x) i
        (test d (s.eval z x) (j.eval z x) c) := by
  rw [field, Term.eval, Term.eval, eval_digit, Q.eval_zero, eval_gather _ _ _ _ _ _ _ _ _ _ hn i c hN hi hc,
    Boot.field, MixedInput.isolate]
  simp only [test, raw_none]
  cases digit d (s.eval z x) (j.eval z x) 0 <;> rfl

#print axioms eval_gather
#print axioms eval_field

end CCV.SeedCursor
