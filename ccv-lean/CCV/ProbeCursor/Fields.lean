import CCV.ProbeCursor.FieldsPanel

namespace CCV.ProbeCursor
open IndexExpr Registers RowCursor
open MixedDigits.Dictionary (encodeOp)
open SeedCursor

variable {v : Nat}

private def underFive (e : Expr v) : Expr (v+5) := e.wk.wk.wk.wk.wk

private def image (N r x : Expr v) : Expr v := x+5+(N+5)*r

private theorem eval_image (N r x : Expr v) (z : Nat) (d : Bank v)
    (X : Fin (N.eval z d)) (hx : x.eval z d = X.val) :
    (image N r x).eval z d = MixedProbe.imageField (r.eval z d) X := by
  change x.eval z d + 5 + (N.eval z d + 5) * r.eval z d = _
  rw [hx]
  rfl

private def wordsTerm (m P N r x y : Expr v) (body : Term (v+7)) : Term v :=
  let b := underFive m
  let s := underFive (Header.scale m P N)
  SeedCursor.header m P N r <|
    Header.mux b s (underFive (image N r x)) <|
      Header.mux b.wk s.wk (underFive (image N r y)).wk body

private theorem eval_wordsTerm (m P N r x y : Expr v) (body : Term (v+7)) (z : Nat) (d : Bank v)
    (X Y : Fin (N.eval z d)) (hx : x.eval z d = X.val) (hy : y.eval z d = Y.val) :
    (wordsTerm m P N r x y body).eval z d =
      MixedProbe.readWords (m.eval z d) (P.eval z d) (r.eval z d) X Y fun h s t =>
        body.eval z (push t (push s (push h.b (push h.a (push h.q (push h.p (push h.tag d))))))) := by
  simp only [wordsTerm, SeedCursor.eval_header, Header.eval_mux, underFive, TransCursor.eval_shift,
    eval_image N r x z d X hx, eval_image N r y z d Y hy]
  rfl

/-- Read the scalar header and both images before the four panel fields.
    The newest registers hold the encoded right and left operands. -/
def fieldsTerm (m P N r x y : Expr v) (body : Term (v+11)) : Term v :=
  let lift := fun e : Expr v => (underFive e).wk.wk
  wordsTerm m P N r x y (Short.panel (lift m) (lift P) (lift N) (lift r) body)

theorem eval_fieldsTerm (m P N r x y : Expr v) (body : Term (v+11)) (z : Nat) (d : Bank v)
    (X Y : Fin (N.eval z d)) (hx : x.eval z d = X.val) (hy : y.eval z d = Y.val) :
    (fieldsTerm m P N r x y body).eval z d =
      MixedProbe.readWords (m.eval z d) (P.eval z d) (r.eval z d) X Y fun h s t =>
      MixedProbe.fields (m.eval z d) (P.eval z d) (N.eval z d) (r.eval z d) fun c start l u =>
        body.eval z (push (encodeOp u) (push (encodeOp l) (push start (push c.toNat
          (push t (push s (push h.b (push h.a (push h.q (push h.p (push h.tag d))))))))))) := by
  rw [fieldsTerm, eval_wordsTerm _ _ _ _ _ _ _ _ _ X Y hx hy]
  simp only [Short.eval_panel, underFive, TransCursor.eval_shift]

#print axioms eval_fieldsTerm

end CCV.ProbeCursor
