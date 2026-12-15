import CCV.PanelCursor.Clip
import CCV.RowCursor.Catalog
import CCV.MixedInput.Network

namespace CCV.PanelCursor
open Registers IndexExpr RowCursor Encoding.Extra

variable {v : Nat}

def bits (m n N : Expr v) : Expr v := (15 + m + 2*n + N).log + 1
def span (m n N : Expr v) : Expr v := (15 + m + 2*n + N).top * 2
def inputs (m n N : Expr v) : Expr v := m + bits m n N * ((N+5)*n)

theorem eval_bits (m n N : Expr v) (z : Nat) (x : Bank v) :
    (bits m n N).eval z x = Mixed.size (m.eval z x) (n.eval z x) (N.eval z x) := rfl

theorem eval_span (m n N : Expr v) (z : Nat) (x : Bank v) :
    (span m n N).eval z x = 2 ^ Mixed.size (m.eval z x) (n.eval z x) (N.eval z x) :=
  (Nat.pow_succ 2 (15 + m.eval z x + 2*n.eval z x + N.eval z x).log2).symm

theorem eval_inputs (m n N : Expr v) (z : Nat) (x : Bank v) :
    (inputs m n N).eval z x = MixedInput.inputs (m.eval z x) (n.eval z x) (N.eval z x) := rfl

def pitch (n : Expr v) : Expr v := 17*n + 5
def width (n : Expr v) : Expr v := (10*n + 5) * pitch n
def offset (m n N t : Expr v) : Expr v := inputs m n N + t*width n

def prev (m n N t p q : Expr v) : Term v := .var (offset m n N t + (p*pitch n + q))

theorem eval_prev (m n N t p q : Expr v) (z : Nat) (x : Bank v) :
    (prev m n N t p q).eval z x = MixedInput.prev (m.eval z x) (n.eval z x) (N.eval z x)
      (t.eval z x) (p.eval z x) (q.eval z x) := rfl

def isolate (m n N : Expr v) (e : Term v) : Term v := clipTerm (inputs m n N) e

theorem eval_isolate (m n N : Expr v) (e : Term v) (z : Nat) (x : Bank v) :
    (isolate m n N e).eval z x = MixedInput.isolate (m.eval z x) (n.eval z x) (N.eval z x)
      (e.eval z x) := eval_clipTerm _ _ _ _

def allFin (n : Expr v) (body : Term (v+1)) : Term v :=
  .all n (.iteLt (.var 0) n.wk body (.lit true))

theorem eval_allFin (n : Expr v) (body : Term (v+1)) (z : Nat) (x : Bank v) :
    (allFin n body).eval z x = Mixed.allFin (n.eval z x) (fun i => body.eval z (push i.val x)) := by
  rw [allFin, Term.eval_all, Mixed.allFin]
  refine congrArg (Encoding.allTree _) (funext fun i => ?_)
  rw [Term.eval, Expr.eval_wk]
  change (if i < n.eval z x then body.eval z (push i x) else Words.Expr.lit true) = _
  split <;> simp_all only

def fieldEq (m n N j a : Expr v) : Term v :=
  RowCursor.eqBits (m + bits m n N * j) (bits m n N) a

theorem eval_fieldEq (m n N j a : Expr v) (z : Nat) (x : Bank v) :
    (fieldEq m n N j a).eval z x = Mixed.fieldEq (m.eval z x)
      (Mixed.size (m.eval z x) (n.eval z x) (N.eval z x)) (j.eval z x) (a.eval z x) :=
  RowCursor.eval_eqBits _ _ _ _ _

def mux (m n N j : Expr v) (body : Term (v+1)) : Term v :=
  .any (span m n N) (.and (fieldEq m.wk n.wk N.wk j.wk (.var 0)) body)

theorem eval_mux (m n N j : Expr v) (body : Term (v+1)) (z : Nat) (x : Bank v) :
    (mux m n N j body).eval z x = Mixed.mux (m.eval z x)
      (Mixed.size (m.eval z x) (n.eval z x) (N.eval z x)) (j.eval z x)
      (fun a => body.eval z (push a x)) := by
  simp only [mux, Term.eval_any, eval_span, Term.eval, eval_fieldEq, Expr.eval_wk]
  rfl

def recordBank {N : Nat} (r : Mixed.Record N) (x : Bank v) : Bank (v+5) :=
  push r.b (push r.a (push r.q (push r.p (push r.tag x))))

/-- Match the nested enumeration order tag, p, q, a, b. The last field
    shadows the previous four; no image table enters the state. -/
def header (m n N i : Expr v) (body : Term (v+5)) : Term v :=
  let j := (N+5)*i
  mux m n N (0+j) <|
  mux m.wk n.wk N.wk (1+j).wk <|
  mux m.wk.wk n.wk.wk N.wk.wk (2+j).wk.wk <|
  mux m.wk.wk.wk n.wk.wk.wk N.wk.wk.wk (3+j).wk.wk.wk <|
  mux m.wk.wk.wk.wk n.wk.wk.wk.wk N.wk.wk.wk.wk (4+j).wk.wk.wk.wk body

theorem eval_header (m n N i : Expr v) (body : Term (v+5)) (z : Nat) (x : Bank v) :
    (header m n N i body).eval z x = Mixed.header (m.eval z x) (n.eval z x) (N.eval z x)
      (i.eval z x) (fun r => body.eval z (recordBank r x)) := by
  simp only [header, eval_mux, Expr.eval_wk]
  rfl

#print axioms eval_isolate
#print axioms eval_allFin
#print axioms eval_mux
#print axioms eval_header

end CCV.PanelCursor
