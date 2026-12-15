import CCV.RowCursor.Term

namespace CCV.RowCursor
open Registers IndexExpr Model

variable {v : Nat}

/-- Selecting a literal by address must not introduce a Boolean equality circuit. -/
private def portCase (a b : Expr v) (yes no : Term v) : Term v :=
  .iteLt a b no (.iteLt b a no yes)

private theorem eval_portCase (a b : Expr v) (yes no : Term v) (z : Nat) (x : Bank v) :
    (portCase a b yes no).eval z x =
      if a.eval z x = b.eval z x then yes.eval z x else no.eval z x := by
  simp only [portCase, Term.eval]
  split
  · rw [ite_eq_right (by omega)]
  split
  · rw [ite_eq_right (by omega)]
  · rw [ite_eq_left (by omega)]

private def singlePort (p a : Expr v) : Term v := portCase p a (.lit true) (.lit false)

private def eitherPort (p a b : Expr v) : Term v := portCase p a (.lit true) (singlePort p b)

private theorem eval_singlePort (p a : Expr v) (z : Nat) (x : Bank v) :
    (singlePort p a).eval z x = .lit (decide (p.eval z x = a.eval z x)) := by
  rw [singlePort, eval_portCase]
  split <;> simp_all [Term.eval]

private theorem eval_eitherPort (p a b : Expr v) (z : Nat) (x : Bank v) :
    (eitherPort p a b).eval z x =
      .lit (decide (p.eval z x = a.eval z x ∨ p.eval z x = b.eval z x)) := by
  rw [eitherPort, eval_portCase, eval_singlePort]
  split <;> simp_all [Term.eval]

/-- Tags 0 and 3 have no output; only tag 6 has a second output. -/
def produces (j tag p : Expr v) : Term v :=
  let one := singlePort p (2*j)
  .iteLt tag (.lit 1) (.lit false) <|
    .iteLt tag (.lit 3) one <|
      .iteLt tag (.lit 4) (.lit false) <|
        .iteLt tag (.lit 6) one (eitherPort p (2*j) (2*j+1))

theorem eval_produces (j tag p : Expr v) (g : BGate) (z : Nat) (x : Bank v)
    (ht : tag.eval z x = (Encoding.encodeRow g).tag) :
    (produces j tag p).eval z x = .lit (decide (Encoding.Produces (j.eval z x) g (p.eval z x))) := by
  cases g <;>
    simp only [produces, Term.eval, Expr.eval, ht, Encoding.encodeRow, eval_singlePort,
      eval_eitherPort] <;> rfl

/-- Membership in the reference list is one literal, including for a comparison. -/
def refs (tag a b p : Expr v) : Term v :=
  .iteLt tag (.lit 3) (.lit false) <|
    .iteLt tag (.lit 6) (singlePort p a) (eitherPort p a b)

theorem eval_refs (tag a b p : Expr v) (g : BGate) (z : Nat) (x : Bank v)
    (ht : tag.eval z x = (Encoding.encodeRow g).tag)
    (ha : a.eval z x = (Encoding.encodeRow g).p) (hb : b.eval z x = (Encoding.encodeRow g).q) :
    (refs tag a b p).eval z x = .lit (decide (p.eval z x ∈ g.refs)) := by
  cases g <;> simp [refs, Term.eval, Expr.eval, ht, ha, hb, Encoding.encodeRow,
    eval_singlePort, eval_eitherPort, BGate.refs]

/-- Keep the distinctness leaf separate from the ordered reference checks. -/
def testRefs (tag a b : Expr v) (fa fb : Term v) : Term v :=
  .and (.iteLt tag (.lit 6) (.lit true) (portCase a b (.lit false) (.lit true)))
    (.iteLt tag (.lit 3) (.lit true) (.iteLt tag (.lit 6) fa (.and fa fb)))

theorem eval_testRefs (tag a b : Expr v) (fa fb : Term v) (g : BGate)
    (f : Nat → Words.Expr) (z : Nat) (x : Bank v)
    (ht : tag.eval z x = (Encoding.encodeRow g).tag)
    (ha : a.eval z x = (Encoding.encodeRow g).p) (hb : b.eval z x = (Encoding.encodeRow g).q)
    (hfa : fa.eval z x = f (Encoding.encodeRow g).p)
    (hfb : fb.eval z x = f (Encoding.encodeRow g).q) :
    (testRefs tag a b fa fb).eval z x =
      .and (.lit (decide g.refs.Nodup)) (Encoding.onRefs g f) := by
  cases g <;> simp [testRefs, Term.eval, Expr.eval, eval_portCase, ht, ha, hb, hfa, hfb,
    Encoding.encodeRow, BGate.refs, Encoding.onRefs]
  split <;> simp_all

#print axioms eval_produces
#print axioms eval_refs
#print axioms eval_testRefs

end CCV.RowCursor
