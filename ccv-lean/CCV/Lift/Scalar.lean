import CCV.Lift.ScalarRat
import CCV.Lift.ScalarTemplates
import CCV.Lift.ScalarStep

namespace CCV.Lift.Scalar

open CCV.Model Positive
variable {F : Type} [Positive F]

def alg (R : F) : Alg lang F := ⟨source R, fun _ => inv, fun _ => mean⟩

theorem eval_cmp (x : Nat → Bool) (R : F) {v : Nat → Option F} {p q : Nat} {X Y : F}
    (hp : v p = some X) (hq : v q = some Y) :
    Block.eval (emit x (.cmp p q)) (alg R) v = (some (meet R X Y), some (join R X Y)) := by
  simp [Block.eval, emit, meetExpr, joinExpr, Expr.eval, alg, hp, hq, source, meet_mean, join_mean]

/-- At unit scale even an internal subexpression is one, provided just its
own referenced ports have been initialized to one. -/
theorem eval_one (e : Expr lang) (v : Nat → Option F)
    (h : ∀ p ∈ e.refs, v p = some one) : e.eval (alg one) v = some one := by
  induction e with
  | port p => exact h p (.head _)
  | src b =>
    change Bool at b
    cases b
    · exact congrArg some inv_one
    · rfl
  | un a e ih =>
    rw [Expr.eval, ih h]
    exact congrArg some inv_one
  | bin a e f ih jh =>
    rw [Expr.eval, ih (fun p hp => h p (List.mem_append_left _ hp)),
      jh (fun p hp => h p (List.mem_append_right _ hp))]
    exact congrArg some (mean_self _)

/-- The compiler only sees the input assignment and syntax. The branch
choice in `corrected` is made here, after evaluating the Boolean gate. -/
theorem local_rule (x : Nat → Bool) {F : Type} [Positive F] (R : F) :
    Local (boolean x) (emit x) (alg R) (Cert R) (Step (F := F)) := by
  intro g w z hz v d get
  change g.eval x w = some z at hz
  cases g with
  | pad =>
    cases hz
    exact ⟨(none, none), .absent, .absent, .pad⟩
  | input i =>
    cases hz
    exact ⟨(some one, none), .present (source_cert R (x i)), .absent, .input⟩
  | const b =>
    cases hz
    exact ⟨(some one, none), .present (source_cert R b), .absent, .const⟩
  | drop p =>
    obtain ⟨b, X, t, hw, _, hd, _⟩ := get p (.head _)
    rw [BGate.eval, hw] at hz
    cases hz
    refine ⟨(none, none), .absent, .absent, ?_⟩
    change Step _ ([p].filterMap d) []
    rw [List.filterMap_cons, hd]
    exact .drop
  | copy p =>
    obtain ⟨b, X, t, hw, hv, hd, hc⟩ := get p (.head _)
    rw [BGate.eval, hw] at hz
    cases hz
    refine ⟨(some t, none), ?_, .absent, ?_⟩
    · change Linked _ (some b) (v p) (some t)
      rw [hv]
      exact .present hc
    · change Step _ ([p].filterMap d) [t]
      rw [List.filterMap_cons, hd]
      exact .copy
  | neg p =>
    obtain ⟨b, X, t, hw, hv, hd, hc⟩ := get p (.head _)
    rw [BGate.eval, hw] at hz
    cases hz
    refine ⟨(some t, none), ?_, .absent, ?_⟩
    · change Linked _ (some (!b)) ((v p).map inv) (some t)
      rw [hv]
      exact .present hc.neg
    · change Step _ ([p].filterMap d) [t]
      rw [List.filterMap_cons, hd]
      exact .neg
  | cmp p q =>
    obtain ⟨b, X, t, hp, hv, hd, hc⟩ := get p (.head _)
    obtain ⟨c, Y, u, hq, hw, he, hk⟩ := get q (.tail _ (.head _))
    rw [BGate.eval, hp, hq] at hz
    cases hz
    obtain ⟨hl, hr⟩ := corrected_cert hc hk
    rw [eval_cmp x R hv hw]
    let z := corrected b c t u
    refine ⟨(some z.1, some z.2), .present hl, .present hr, ?_⟩
    change Step _ ([p, q].filterMap d) [z.1, z.2]
    simp only [List.filterMap_cons, hd, he]
    exact .cmp (corrected_two b c t u)

theorem rational_local (x : Nat → Bool) (h : Nat) :
    Local (boolean x) (emit x) (alg (PosRat.scale h)) (Cert (PosRat.scale h))
      (Step (F := PosRat)) := local_rule x (PosRat.scale h)

#print axioms eval_cmp
#print axioms eval_one
#print axioms local_rule
#print axioms rational_local

end CCV.Lift.Scalar
