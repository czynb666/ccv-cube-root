import CCV.RowCursor.Catalog
import CCV.Encoding.MixedBus

namespace CCV.SeedCursor
open Registers IndexExpr RowCursor

variable {v : Nat}

namespace Header

def scale (m P N : Expr v) : Expr v := 15 + m + 2*P + N

/-- A field has `log2 s + 1` bits, hence twice the leading power of `s`
    alternatives. This also supplies the scale for the start counter. -/
def span (s : Expr v) : Expr v := s.top * 2

theorem eval_span (s : Expr v) (z : Nat) (x : Bank v) :
    (span s).eval z x = 2 ^ Encoding.Extra.width (s.eval z x) :=
  (Nat.pow_succ 2 (s.eval z x).log2).symm

def mux (m s j : Expr v) (body : Term (v+1)) : Term v :=
  let w := s.log + 1
  .any (span s) (.and (eqBits (m + w*j).wk w.wk (.var 0)) body)

theorem eval_mux (m s j : Expr v) (body : Term (v+1)) (z : Nat) (x : Bank v) :
    (mux m s j body).eval z x = Encoding.Extra.Mixed.mux (m.eval z x)
      (Encoding.Extra.width (s.eval z x)) (j.eval z x) (fun a => body.eval z (push a x)) := by
  simp only [mux, Term.eval_any, eval_span, Term.eval, eval_eqBits, Expr.eval_wk]
  rfl

end Header

/-- Read tag, p, q, a, b in order. The most recent field is at index zero. -/
def header (m P N r : Expr v) (body : Term (v+5)) : Term v :=
  let s := Header.scale m P N
  let j := (N+5)*r
  Header.mux m s (0+j) <|
    Header.mux m.wk s.wk (1+j).wk <|
      Header.mux m.wk.wk s.wk.wk (2+j).wk.wk <|
        Header.mux m.wk.wk.wk s.wk.wk.wk (3+j).wk.wk.wk <|
          Header.mux m.wk.wk.wk.wk s.wk.wk.wk.wk (4+j).wk.wk.wk.wk body

theorem eval_header (m P N r : Expr v) (body : Term (v+5)) (z : Nat) (x : Bank v) :
    (header m P N r body).eval z x =
      Encoding.Extra.Mixed.header (m.eval z x) (P.eval z x) (N.eval z x) (r.eval z x)
        (fun h => body.eval z (push h.b (push h.a (push h.q (push h.p (push h.tag x)))))) := by
  simp only [header, Header.eval_mux, Expr.eval_wk]
  rfl

#print axioms Header.eval_mux
#print axioms eval_header

end CCV.SeedCursor
