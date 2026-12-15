import CCV.RowCursor.Term

namespace CCV.PanelCursor
open Registers IndexExpr RowCursor Encoding.Circuit
variable {v k : Nat}

private theorem clip_rule (bound z cap : Nat) (x : Bank k) (out : Nat → Words.Expr)
    (next : Bank k → Words.Expr) (r : Rule k) :
    r.eval z cap (fun i => clip bound (out i)) (fun s => clip bound (next s)) x =
      clip bound (r.eval z cap out next x) := by
  induction r with
  | lit | out | again => rfl
  | not _ ih => rw [Rule.eval, Rule.eval, ih, clip]
  | and _ _ ih ig | or _ _ ih ig | xor _ _ ih ig => rw [Rule.eval, Rule.eval, ih, ig, clip]
  | iteLt _ _ _ _ ih ig => rw [Rule.eval, Rule.eval, ih, ig]; split <;> rfl

private theorem clip_run (bound z cap : Nat) (out : Nat → Words.Expr) (r : Rule k) (t : Nat) :
    r.run z cap (fun i => clip bound (out i)) t = fun s => clip bound (r.run z cap out t s) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext s
    rw [Rule.run, ih, clip_rule, Rule.run]

/-- Only a term's variable leaves read a wire. Recursive rules reach those
    leaves through their continuation, under one extra bound index. -/
def clipTerm {v : Nat} (bound : Expr v) : Term v → Term v
  | .lit b => .lit b
  | .var i => .iteLt i bound (.var i) (.lit false)
  | .not a => .not (clipTerm bound a)
  | .and a b => .and (clipTerm bound a) (clipTerm bound b)
  | .or a b => .or (clipTerm bound a) (clipTerm bound b)
  | .xor a b => .xor (clipTerm bound a) (clipTerm bound b)
  | .iteLt a b t f => .iteLt a b (clipTerm bound t) (clipTerm bound f)
  | .iter fuel cap init rule body => .iter fuel cap init rule (clipTerm bound.wk body)

theorem eval_clipTerm (bound : Expr v) (e : Term v) (z : Nat) (x : Bank v) :
    (clipTerm bound e).eval z x = clip (bound.eval z x) (e.eval z x) := by
  induction e with
  | lit => rfl
  | var i => rw [clipTerm, Term.eval, Term.eval, Term.eval, Term.eval, clip]
  | not _ ih => rw [clipTerm, Term.eval, Term.eval, ih, clip]
  | and _ _ ih ig | or _ _ ih ig | xor _ _ ih ig => rw [clipTerm, Term.eval, Term.eval, ih, ig, clip]
  | iteLt _ _ _ _ ih ig => rw [clipTerm, Term.eval, Term.eval, ih, ig]; split <;> rfl
  | iter fuel cap init rule body ih =>
    have he (i : Nat) : (clipTerm bound.wk body).eval z (push i x) =
        clip (bound.eval z x) (body.eval z (push i x)) := by
      rw [ih, Expr.eval_wk]; rfl
    rw [clipTerm, Term.eval, Term.eval, funext he, clip_run]

#print axioms eval_clipTerm
end CCV.PanelCursor
