import CCV.TreeCursor.TwigBit
import CCV.IndexExpr.Rows
import CCV.RowLayout.Network
import CCV.TreeCursor.Fold

namespace CCV.RowCursor
open Registers IndexExpr

/-- A single recursive layer. Outgoing edges either re-enter this layer
    with bounded counters, or transfer to a fixed continuation at an index. -/
inductive Rule (k : Nat) where
  | lit (b : Bool)
  | out (i : Expr k)
  | again (next : Fin k → Expr k)
  | not (a : Rule k)
  | and (a b : Rule k)
  | or (a b : Rule k)
  | xor (a b : Rule k)
  | iteLt (a b : Expr k) (t f : Rule k)

namespace Rule
variable {k : Nat}

def eval (z cap : Nat) (out : Nat → Words.Expr) (again : Bank k → Words.Expr)
    (x : Bank k) : Rule k → Words.Expr
  | .lit b => .lit b
  | .out i => out (i.eval z x)
  | .again next => again (fun j => min cap ((next j).eval z x))
  | .not a => .not (a.eval z cap out again x)
  | .and a b => .and (a.eval z cap out again x) (b.eval z cap out again x)
  | .or a b => .or (a.eval z cap out again x) (b.eval z cap out again x)
  | .xor a b => .xor (a.eval z cap out again x) (b.eval z cap out again x)
  | .iteLt a b t f => if a.eval z x < b.eval z x then t.eval z cap out again x
      else f.eval z cap out again x

def run (r : Rule k) (z cap : Nat) (out : Nat → Words.Expr) : Nat → Bank k → Words.Expr
  | 0, _ => .lit false
  | n+1, x => r.eval z cap out (r.run z cap out n) x

end Rule

inductive Term : Nat → Type where
  | lit {v} (b : Bool) : Term v
  | var {v} (i : Expr v) : Term v
  | not {v} (a : Term v) : Term v
  | and {v} (a b : Term v) : Term v
  | or {v} (a b : Term v) : Term v
  | xor {v} (a b : Term v) : Term v
  | iteLt {v} (a b : Expr v) (t f : Term v) : Term v
  | iter {v k} (fuel cap : Expr v) (init : Fin k → Expr v) (rule : Rule k)
      (body : Term (v+1)) : Term v

namespace Term
variable {v r : Nat}

def eval (z : Nat) {v : Nat} (x : Bank v) : Term v → Words.Expr
  | .lit b => .lit b
  | .var i => .var (i.eval z x)
  | .not a => .not (a.eval z x)
  | .and a b => .and (a.eval z x) (b.eval z x)
  | .or a b => .or (a.eval z x) (b.eval z x)
  | .xor a b => .xor (a.eval z x) (b.eval z x)
  | .iteLt a b t f => if a.eval z x < b.eval z x then t.eval z x else f.eval z x
  | .iter fuel cap init rule body => rule.run z (cap.eval z x) (fun i => body.eval z (push i x))
      (fuel.eval z x) (fun j => (init j).eval z x)

def subst {v r : Nat} (σ : Fin v → Expr r) : Term v → Term r
  | .lit b => .lit b
  | .var i => .var (i.subst σ)
  | .not a => .not (a.subst σ)
  | .and a b => .and (a.subst σ) (b.subst σ)
  | .or a b => .or (a.subst σ) (b.subst σ)
  | .xor a b => .xor (a.subst σ) (b.subst σ)
  | .iteLt a b t f => .iteLt (a.subst σ) (b.subst σ) (t.subst σ) (f.subst σ)
  | .iter fuel cap init rule body => .iter (fuel.subst σ) (cap.subst σ)
      (fun j => (init j).subst σ) rule (body.subst (Expr.extend σ))

theorem eval_subst (e : Term v) (σ : Fin v → Expr r) (z : Nat) (s : Bank r) :
    (e.subst σ).eval z s = e.eval z (fun j => (σ j).eval z s) := by
  induction e generalizing r with
  | lit => rfl
  | var => rw [subst, eval, eval, Expr.eval_subst]
  | not _ ih => rw [subst, eval, eval, ih]
  | and _ _ ih ig | or _ _ ih ig | xor _ _ ih ig => rw [subst, eval, eval, ih, ig]
  | iteLt _ _ _ _ ih ig => rw [subst, eval, eval, Expr.eval_subst, Expr.eval_subst, ih, ig]
  | iter fuel cap init rule body ih =>
    simp only [subst, eval, Expr.eval_subst]
    have e (i : Nat) : (body.subst (Expr.extend σ)).eval z (push i s) =
        body.eval z (push i (fun j => (σ j).eval z s)) := by
      rw [ih]
      refine congrArg (fun x => body.eval z x) (funext fun j => ?_)
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact (σ j).eval_wk z (push i s)
    rw [funext e]

def wk (e : Term v) : Term (v+1) := e.subst (fun i => .var i.succ)

theorem eval_wk (e : Term v) (z : Nat) (s : Bank (v+1)) :
    e.wk.eval z s = e.eval z (fun i => s i.succ) := e.eval_subst _ _ _

def splitRule (c : Bool) : Rule 2 :=
  let n : Expr 2 := .var 0
  let off : Expr 2 := .var 1
  let l : Rule 2 := .again (Fin.cases (n / 2) (fun _ => off))
  let r : Rule 2 := .again (Fin.cases (n - n / 2) (fun _ => off + n / 2))
  .iteLt n 1 (.lit c) (.iteLt n 2 (.out off) (if c then .and l r else .or l r))

def fold (c : Bool) (n : Expr v) (body : Term (v+1)) : Term v :=
  .iter (n+1) n (Fin.cases n (fun _ => 0)) (splitRule c) body

def any (n : Expr v) (body : Term (v+1)) : Term v := fold false n body
def all (n : Expr v) (body : Term (v+1)) : Term v := fold true n body

private def pair (n off : Nat) : Bank 2 := Fin.cases n (fun _ => off)

private theorem split_run (c : Bool) (z cap : Nat) (out : Nat → Words.Expr)
    (fuel n off : Nat) (hf : n < fuel) (hs : n + off ≤ cap) :
    (splitRule c).run z cap out fuel (pair n off) =
      TreeCursor.Fold.tree c n (fun i => out (off+i)) := by
  induction fuel generalizing n off with
  | zero => omega
  | succ fuel ih =>
    rw [Rule.run]
    rcases show n = 0 ∨ n = 1 ∨ 1 < n by omega with rfl | rfl | hn
    · rw [TreeCursor.Fold.tree_zero]; rfl
    · rw [TreeCursor.Fold.tree_one, Nat.add_zero]; rfl
    have eq (a b : Expr 2) (ha : a.eval z (pair n off) ≤ cap) (hb : b.eval z (pair n off) ≤ cap) :
        (fun j => min cap ((Fin.cases (motive := fun _ : Fin 2 => Expr 2) a (fun _ => b) j).eval z
          (pair n off))) = pair (a.eval z (pair n off)) (b.eval z (pair n off)) := by
      funext j
      cases j using Fin.cases with
      | zero => exact Nat.min_eq_right ha
      | succ _ => exact Nat.min_eq_right hb
    let m : Expr 2 := .var 0
    let i : Expr 2 := .var 1
    let l : Rule 2 := .again (Fin.cases (m / 2) (fun _ => i))
    let r : Rule 2 := .again (Fin.cases (m - m / 2) (fun _ => i + m / 2))
    let run := (splitRule c).run z cap out fuel
    have el : l.eval z cap out run (pair n off) = run (pair (n / 2) off) := by
      unfold l
      rw [Rule.eval, eq (m/2) i (by change n/2 ≤ cap; omega) (by change off ≤ cap; omega)]
      rfl
    have er : r.eval z cap out run (pair n off) = run (pair (n - n / 2) (off + n / 2)) := by
      unfold r
      rw [Rule.eval, eq (m-m/2) (i+m/2) (by change n - n/2 ≤ cap; omega)
        (by change off + n/2 ≤ cap; omega)]
      rfl
    change (if n < 1 then _ else if n < 2 then _ else
      (if c then Rule.and l r else Rule.or l r).eval z cap out run (pair n off)) = _
    rw [ite_eq_right (by omega), ite_eq_right (by omega), TreeCursor.Fold.tree_split c _ hn]
    have hl := el.trans (ih (n / 2) off (by omega) (by omega))
    have hr := er.trans (ih (n - n / 2) (off + n / 2) (by omega) (by omega))
    cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true, Rule.eval, hl, hr, Nat.add_assoc]

theorem eval_fold (c : Bool) (n : Expr v) (body : Term (v+1)) (z : Nat) (x : Bank v) :
    (fold c n body).eval z x = TreeCursor.Fold.tree c (n.eval z x) (fun i => body.eval z (push i x)) := by
  have h : (fun j => (Fin.cases (motive := fun _ : Fin 2 => Expr v) n (fun _ => 0) j).eval z x) =
      pair (n.eval z x) 0 := by funext j; cases j using Fin.cases <;> rfl
  rw [fold, eval, h, show (n+1).eval z x = n.eval z x + 1 from rfl]
  simpa only [Nat.zero_add] using split_run c z (n.eval z x) (fun i => body.eval z (push i x))
    (n.eval z x + 1) (n.eval z x) 0 (Nat.lt_succ_self _) (Nat.le_refl _)

theorem eval_any (n : Expr v) (body : Term (v+1)) (z : Nat) (x : Bank v) :
    (any n body).eval z x = Encoding.anyTree (n.eval z x) (fun i => body.eval z (push i x)) :=
  eval_fold false n body z x

theorem eval_all (n : Expr v) (body : Term (v+1)) (z : Nat) (x : Bank v) :
    (all n body).eval z x = Encoding.allTree (n.eval z x) (fun i => body.eval z (push i x)) :=
  eval_fold true n body z x

#print axioms eval_subst
#print axioms eval_any
#print axioms eval_all

end Term
end CCV.RowCursor
