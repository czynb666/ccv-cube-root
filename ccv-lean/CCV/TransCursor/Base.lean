import CCV.NamedGraph.Roots
import CCV.RowCursor.Term

namespace CCV.TransCursor
open Registers IndexExpr RowCursor

variable {v : Nat}

def span (m w n : Expr v) := (m+w+n).top * 2

theorem eval_span (m w n : Expr v) (z : Nat) (x : Bank v) :
    (span m w n).eval z x = 2 ^ Encoding.Extra.Named.size (m.eval z x) (w.eval z x) (n.eval z x) :=
  (Nat.pow_succ 2 (m.eval z x + w.eval z x + n.eval z x).log2).symm

def binary (a k : Expr v) : Term v :=
  .iteLt (TreeCursor.Twig.digit a k) 1 (.lit false) (.lit true)

theorem eval_binary (a k : Expr v) (z : Nat) (x : Bank v) :
    (binary a k).eval z x = Encoding.Extra.binary (a.eval z x) (k.eval z x) := by
  rw [binary, Term.eval, TreeCursor.Twig.eval_digit, Encoding.Extra.binary]
  cases Encoding.Extra.digit (a.eval z x) (k.eval z x) <;> rfl

def col (m w n i k : Expr v) : Term v := .var (m + NamedGraph.Roots.field m w n * i + k)

theorem eval_col (m w n i k : Expr v) (z : Nat) (x : Bank v) :
    (col m w n i k).eval z x = Encoding.Extra.Named.col (m.eval z x) (w.eval z x) (n.eval z x)
      (i.eval z x) (k.eval z x) := rfl

def get (t : Term (v+1)) (i : Expr v) : Term v := t.subst (Fin.cases i Expr.var)

theorem eval_get (t : Term (v+1)) (i : Expr v) (z : Nat) (x : Bank v) :
    (get t i).eval z x = t.eval z (push (i.eval z x) x) := by
  rw [get, Term.eval_subst]
  refine congrArg (fun y => t.eval z y) (funext fun j => ?_)
  cases j using Fin.cases <;> rfl

/-- Bind an outer address while leaving the word's bit at register zero. -/
def up (t : Term (v+1)) : Term (v+2) :=
  t.subst (Fin.cases (.var 0) (fun i => .var i.succ.succ))

theorem eval_up (t : Term (v+1)) (z : Nat) (x : Bank v) (j k : Nat) :
    (up t).eval z (push k (push j x)) = t.eval z (push k x) := by
  rw [up, Term.eval_subst]
  refine congrArg (fun y => t.eval z y) (funext fun i => ?_)
  cases i using Fin.cases <;> rfl

theorem eval_shift (a : Expr v) (z : Nat) (x : Bank v) (i : Nat) :
    a.wk.eval z (push i x) = a.eval z x := a.eval_wk z (push i x)

#print axioms eval_span
#print axioms eval_binary
#print axioms eval_get
#print axioms eval_up
end CCV.TransCursor
