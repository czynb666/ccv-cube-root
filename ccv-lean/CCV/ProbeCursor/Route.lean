import CCV.ProbeCursor.Head
import CCV.PanelCursor.Base
import CCV.SeedCursor.Start
import CCV.MixedProbe.Route
import CCV.MixedRoots.Shape

namespace CCV.ProbeCursor.Route
open IndexExpr Registers RowCursor BuildCursor MixedSchedule

set_option autoImplicit false

abbrev Leaves (P : Nat) := Fin P → Fin 17 → Words.Expr

def tree (m P N j : Nat) (b : Bool) (g : Leaves P) :=
  if P = 0 then Words.Expr.lit b else MixedProbe.route m P N j b g

private def choices (n : Nat) (f : Fin n → Words.Expr) :=
  Encoding.anyTree n fun t => if h : t < n then f ⟨t,h⟩ else .lit false

private def branch (m P N j : Nat) (b : Bool) (g : Leaves P) :=
  choices P fun r => choices 17 fun u =>
    .and (MixedInput.isolate m P N (.and (.lit (decide (u.val ≤ j)))
      (MixedInput.start m P N r (j-u.val)))) (.xor (.lit b) (g r u))

private theorem tree_eq (m P N j : Nat) (b : Bool) (g : Leaves P) :
    tree m P N j b g = if P = 0 then Words.Expr.lit b else
      if j < pad P then .xor (.lit b) (branch m P N j b g) else .lit b := by
  unfold tree MixedProbe.route
  by_cases h : j < pad P
  · rw [dite_eq_left h, ite_eq_left h]; rfl
  · rw [dite_eq_right h, ite_eq_right h]

variable {v n z i : Nat}

def padded (P : Expr v) := (MixedRoots.Shape.pad (.ofExpr P)).term

theorem eval_padded (P : Expr v) (z : Nat) (s : Bank v) :
    (padded P).eval z s = pad (P.eval z s) := (MixedRoots.Shape.pad (.ofExpr P)).spec z s

private def reduce (n : Expr v) (body : Term (v+1)) : Term v :=
  .any n (.iteLt (.var 0) n.wk body (.lit false))

private theorem eval_reduce {k : Expr v} {t : Term (v+1)} {s : Bank v} {f : Fin n → Words.Expr}
    (hk : k.eval z s = n) (ht : ∀ u : Fin n, t.eval z (push u.val s) = f u) :
    (reduce k t).eval z s = choices n f := by
  rw [reduce, Term.eval_any, hk, choices]
  refine congrArg (Encoding.anyTree n) (funext fun a => ?_)
  rw [Term.eval, Expr.eval_wk]
  change (if a < k.eval z s then t.eval z (push a s) else Words.Expr.lit false) = _
  rw [hk]
  split
  next h => exact ht ⟨a,h⟩
  next => rfl

private def address (m P N j r u : Expr v) : Term v :=
  PanelCursor.isolate m P N <| .and (.iteLt j u (.lit false) (.lit true))
    (SeedCursor.start m P N r (j-u))

private theorem eval_address (m P N j r u : Expr v) (z : Nat) (d : Bank v) :
    (address m P N j r u).eval z d =
      MixedInput.isolate (m.eval z d) (P.eval z d) (N.eval z d)
        (.and (.lit (decide (u.eval z d ≤ j.eval z d)))
          (MixedInput.start (m.eval z d) (P.eval z d) (N.eval z d) (r.eval z d)
            (j.eval z d - u.eval z d))) := by
  rw [address, PanelCursor.eval_isolate, Term.eval, Term.eval, SeedCursor.eval_start]
  split
  · rw [decide_eq_false (by omega)]; rfl
  · rw [decide_eq_true (by omega)]; rfl

private def literal (a : Expr v) : Term v := .iteLt a 1 (.lit false) (.lit true)

private theorem eval_literal {a : Expr v} {s : Bank v} {b : Bool} (ha : a.eval z s = b.toNat) :
    (literal a).eval z s = .lit b := by
  rw [literal, Term.eval, ha]; cases b <;> rfl

def term (m P N j e : E) (g : Term 3) : Term 1 :=
  let subs := reduce P <| reduce 17 <|
    .and (address m.wk.wk P.wk.wk N.wk.wk j.wk.wk (.var 1) (.var 0))
      (.xor (literal e.wk.wk) g)
  .iteLt P 1 (literal e) <|
    .iteLt j (padded P) (.xor (literal e) subs) (literal e)

variable {m P N j e w : E} {b : Bool} {G : Leaves (val z i P)}

theorem eval_term (m N j : E) {g : Term 3} (he : val z i e = b.toNat)
    (hg : ∀ r u, g.eval z (push u.val (push r.val (arg i))) = G r u) :
    (term m P N j e g).eval z (arg i) = tree (val z i m) (val z i P) (val z i N) (val z i j) b G := by
  rw [tree_eq, term, Term.eval, Term.eval, eval_padded, eval_literal he]
  change (if val z i P < 1 then Words.Expr.lit b else if val z i j < pad (val z i P) then _ else _) = _
  simp only [Nat.lt_one_iff]
  split
  · rfl
  split
  · rw [Term.eval, eval_literal he, branch]
    apply congrArg (Words.Expr.xor (.lit b))
    apply eval_reduce rfl
    intro r
    apply eval_reduce rfl
    intro u
    have shift (a : E) : a.wk.wk.eval z (push u.val (push r.val (arg i))) = val z i a := by
      rw [Expr.eval_wk, Expr.eval_wk]; rfl
    rw [Term.eval, eval_address, Term.eval, eval_literal ((shift e).trans he), hg r u,
      shift m, shift P, shift N, shift j]
    rfl
  · rfl

private def pick (n w : E) (f : E → E → E) := f (Split.indexE n w) (Split.restE n w)

private theorem pick_ok {raw : Nat} {k : E} {f : E → E → E} {F : Fin n → Words.Expr}
    (hk : val z i k = n)
    (hf : ∀ a p (u : Fin n), val z i a = u.val → Targets z i raw p (f a p) (F u)) :
    Targets z i raw w (pick k w f) (choices n F) := by
  apply Split.any (n := n)
  intro h
  rw [dite_eq_left h]
  have idx : val z i (Split.indexE k w) = Split.index n (val z i w) := by
    rw [val, Split.eval_indexE, show k.eval z (arg i) = n from hk]
  have rest : val z i (Split.restE k w) = Split.rest n (val z i w) := by
    rw [val, Split.eval_restE, show k.eval z (arg i) = n from hk]
  rw [← rest]
  exact hf _ _ _ idx

abbrev Program := E → E → E → E

def predict (P : E) (g : Program) (w : E) :=
  pick P (w/2) fun r v => pick 17 v fun u q => g r u (q/2/2)

theorem predict_ok {g : Program} {M D j : Nat} {b : Bool}
    (hg : ∀ r u p (R : Fin (val z i P)) (U : Fin 17), val z i r = R.val → val z i u = U.val →
      Targets z i (MixedInput.inputs M (val z i P) D) p (g r u p) (G R U)) :
    Targets z i (MixedInput.inputs M (val z i P) D) w (predict P g w)
      (tree M (val z i P) D j b G) := by
  rw [tree_eq]
  split
  · trivial
  split
  · rw [Targets, Along]
    split
    · trivial
    unfold branch predict
    apply pick_ok (w := w/2) rfl
    intro r v R hr
    apply pick_ok rfl
    intro u q U hu
    rw [Targets, Along]
    split
    · exact Along.raw (fun _ h => Or.inl h) _ _
    rw [Along]
    split
    · trivial
    · exact hg r u (q/2/2) R U hr hu
  · trivial

#print axioms eval_term
#print axioms predict_ok
end CCV.ProbeCursor.Route
