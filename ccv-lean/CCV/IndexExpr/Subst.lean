import CCV.IndexExpr.Syntax

namespace CCV.IndexExpr.Expr
open Registers

variable {v r : Nat}

def extendVar (σ : Fin v → Fin r) : Fin (v+1) → Fin (r+1) :=
  Fin.cases 0 fun i => (σ i).succ

def rename {v r : Nat} (σ : Fin v → Fin r) : Expr v → Expr r
  | .lit c => .lit c
  | .param => .param
  | .var i => .var (σ i)
  | .bin op a b => .bin op (a.rename σ) (b.rename σ)
  | .log a => .log (a.rename σ)
  | .top a => .top (a.rename σ)
  | .iteLt a b t f => .iteLt (a.rename σ) (b.rename σ) (t.rename σ) (f.rename σ)
  | .sum a body => .sum (a.rename σ) (body.rename (extendVar σ))

theorem eval_rename (e : Expr v) (σ : Fin v → Fin r) (n : Nat) (x : Bank v) (y : Bank r)
    (h : ∀ i, y (σ i) = x i) : (e.rename σ).eval n y = e.eval n x := by
  induction e generalizing r with
  | lit | param => rfl
  | var i => exact h i
  | bin op a b ia ib => rw [rename, eval, eval, ia σ x y h, ib σ x y h]
  | log a ia | top a ia => rw [rename, eval, eval, ia σ x y h]
  | iteLt a b t f ia ib it iF =>
    rw [rename, eval, eval, ia σ x y h, ib σ x y h, it σ x y h, iF σ x y h]
  | sum a body ia ib =>
    rw [rename, eval, eval, ia σ x y h]
    exact congrArg (fun f => total f (a.eval n x)) (funext fun j =>
      ib (extendVar σ) (push j x) (push j y) (by
        intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact h i))

def wk (e : Expr v) : Expr (v+1) := e.rename Fin.succ

theorem eval_wk (e : Expr v) (n : Nat) (s : Bank (v+1)) :
    e.wk.eval n s = e.eval n (fun i => s i.succ) := e.eval_rename Fin.succ n _ s fun _ => rfl

def extend (σ : Fin v → Expr r) : Fin (v+1) → Expr (r+1) :=
  Fin.cases (.var 0) fun i => (σ i).wk

/-- Simultaneous substitution under a sum preserves its fresh index. -/
def subst {v r : Nat} (σ : Fin v → Expr r) : Expr v → Expr r
  | .lit c => .lit c
  | .param => .param
  | .var i => σ i
  | .bin op a b => .bin op (a.subst σ) (b.subst σ)
  | .log a => .log (a.subst σ)
  | .top a => .top (a.subst σ)
  | .iteLt a b t f => .iteLt (a.subst σ) (b.subst σ) (t.subst σ) (f.subst σ)
  | .sum a body => .sum (a.subst σ) (body.subst (extend σ))

theorem eval_subst (e : Expr v) (σ : Fin v → Expr r) (n : Nat) (s : Bank r) :
    (e.subst σ).eval n s = e.eval n (fun i => (σ i).eval n s) := by
  induction e generalizing r with
  | lit | param | var => rfl
  | bin op a b ia ib => rw [subst, eval, eval, ia, ib]
  | log a ia | top a ia => rw [subst, eval, eval, ia]
  | iteLt a b t f ia ib it iF => rw [subst, eval, eval, ia, ib, it, iF]
  | sum a body ia ib =>
    rw [subst, eval, eval, ia]
    refine congrArg (fun f => total f _) (funext fun j => ?_)
    rw [ib]
    refine congrArg (fun x => body.eval n x) (funext fun i => ?_)
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact (σ i).eval_wk n (push j s)

#print axioms eval_subst

end CCV.IndexExpr.Expr
