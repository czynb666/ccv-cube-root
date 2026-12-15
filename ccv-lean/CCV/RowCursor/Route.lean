import CCV.RowCursor.Path
import CCV.RowCursor.Bank

namespace CCV.RowCursor.Rule
open IndexExpr Registers Replay Sharing TreeCursor

variable {k n d z r B cut : Nat} {α : Type}

/-- A bound is only needed for the payload transferred to the next stage.
    Internal calls are clipped to the stage cap. -/
def bound (r : Nat) : Rule k → Nat
  | .lit _ | .again _ => 0
  | .out i => i.degree r
  | .not a => a.bound r
  | .and a b | .or a b | .xor a b | .iteLt _ _ a b => max (a.bound r) (b.bound r)

def route (a : Branch n α) (σ : Vec n k) (out : Expr k → Path n α)
    (go : Vec k k → Path n α) : Rule k → Path n α
  | .lit c => Path.leaf a (Twig.leaf (.lit c))
  | .out i => out i
  | .again f => go f
  | .not p =>
    let l := p.route a σ out go
    Path.fork a .nand l l
  | .and p q => Path.fork a .and (p.route a σ out go) (q.route a σ out go)
  | .or p q => Path.fork a .or (p.route a σ out go) (q.route a σ out go)
  | .xor p q => Path.fork a .xor (p.route a σ out go) (q.route a σ out go)
  | .iteLt i j p q => Path.pick a (i.subst σ) (j.subst σ) (p.route a σ out go) (q.route a σ out go)

theorem tracks {x : Bank n} {y : Bank k} {a : Branch n α} {ok : α → Gate → Prop}
    {src : Bus} (ha : a.Sound z x ok) (σ : Vec n k) (hs : Vec.read σ z x = y)
    (p : Rule k) (cap : Nat) (out : Expr k → Path n α) (go : Vec k k → Path n α)
    (exit : Nat → Words.Expr) (next : Bank k → Words.Expr)
    (ho : ∀ i : Expr k, i.degree r ≤ p.bound r →
      Path.Tracks z x src cut B ok (exit (i.eval z y)) (out i))
    (hg : ∀ f : Vec k k, Path.Tracks z x src cut B ok
      (next (fun j => min cap ((f j).eval z y))) (go f)) :
    Path.Tracks z x src cut B ok (p.eval z cap exit next y) (p.route a σ out go) := by
  have eq (e : Expr k) : (e.subst σ).eval z x = e.eval z y :=
    (e.eval_subst σ z x).trans (congrArg (fun t => e.eval z t) hs)
  induction p with
  | lit c => exact Path.Tracks.lit ha c
  | out i => exact ho i (Nat.le_refl _)
  | again f => exact hg f
  | not p ih =>
    rw [eval, route]
    exact Path.Tracks.fork ha rfl (ih ho) (ih ho)
  | and p q il ir | or p q il ir | xor p q il ir =>
    rw [bound] at ho
    rw [eval, route]
    exact Path.Tracks.fork ha rfl (il fun i hi => ho i (Nat.le_trans hi (Nat.le_max_left ..)))
      (ir fun i hi => ho i (Nat.le_trans hi (Nat.le_max_right ..)))
  | iteLt i j p q il ir =>
    rw [bound] at ho
    rw [eval, route, ← eq i, ← eq j]
    exact Path.Tracks.pick ha _ _ (il fun u hu => ho u (Nat.le_trans hu (Nat.le_max_left ..)))
      (ir fun u hu => ho u (Nat.le_trans hu (Nat.le_max_right ..)))

#print axioms tracks
end CCV.RowCursor.Rule
