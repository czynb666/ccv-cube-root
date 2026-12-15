import CCV.DraftCursor.Base

namespace CCV.DraftCursor.Front
open Picks IndexExpr Registers Encoding

def leftPort (m t j : Nat) : Nat :=
  if j < 1 then 2*t else 2*(m+m+(t*m+(j-1)))

def rightPort (m t g u : Nat) : Nat :=
  if t < 1 then 2*(m+g) else 2*(m+m+((t-1)*m+u))+1

/-- Guess item `g` and its column `u` in turn `t-1`. At turn zero the
    second check uses turn zero again; its column is not used by the port. -/
def cmpLit (m n t j b g u k : Nat) : Nat :=
  if k < width m then test (addr m n t j k) (g.testBit k)
  else if k < width m + width m then
    test (addr m n (t-1) u (k-width m)) (g.testBit (k-width m))
  else ((encodeRow (.cmp (leftPort m t j) (rightPort m t g u))).bit (fieldWidth m) b).toNat

/-- A query ranges over the description followed by the external input bits.
    Static bits are repeated constants, including in both final literal lanes. -/
def matrix : Matrix := fun m n p a k =>
  let w := fieldWidth m
  let i := p / stride w
  let b := p % stride w
  let d := i - (m+m)
  if p < descLen m then
    if i < m+m then ((encodeRow (.input i)).bit w b).toNat
    else cmpLit m n (d/m) (d%m) b (a/m) (a%m) k
  else (inputs m (p - descLen m)).toNat

variable {v : Nat}

private def rowCode (w b tag l r : Expr v) : Expr v :=
  .iteLt b 3 (TreeCursor.Twig.digit tag b)
    (.iteLt b (3+w) (TreeCursor.Twig.digit l (b-3)) (TreeCursor.Twig.digit r (b-(3+w))))

private theorem eval_rowCode (w b tag l r : Expr v) (z : Nat) (s : Bank v) :
    (rowCode w b tag l r).eval z s =
      ((⟨tag.eval z s, l.eval z s, r.eval z s⟩ : Row).bit (w.eval z s) (b.eval z s)).toNat := by
  simp only [rowCode, Expr.eval, TreeCursor.Twig.eval_digit, MuxCursor.Bit.digit_testBit,
    Row.bit, apply_ite Bool.toNat]
  rfl

private def testCode (i g k : Expr v) : Expr v := 2 + 2*i + TreeCursor.Twig.digit g k

private theorem eval_testCode (i g k : Expr v) (z : Nat) (s : Bank v) :
    (testCode i g k).eval z s = test (i.eval z s) ((g.eval z s).testBit (k.eval z s)) := by
  change 2 + 2*i.eval z s + (TreeCursor.Twig.digit g k).eval z s = _
  rw [TreeCursor.Twig.eval_digit, MuxCursor.Bit.digit_testBit, test]

private def cmpCode (m n t j b g u k : Expr v) : Expr v :=
  let h := (m+2).log + 1
  let l := Expr.iteLt j 1 (2*t) (2*(m+m+(t*m+(j-1))))
  let r := Expr.iteLt t 1 (2*(m+g)) (2*(m+m+((t-1)*m+u))+1)
  .iteLt k h (testCode ((t%n*m+j)*h+k) g k)
    (.iteLt k (h+h) (testCode (((t-1)%n*m+u)*h+(k-h)) g (k-h))
      (rowCode (h+h+1) b 6 l r))

private theorem eval_cmpCode (m n t j b g u k : Expr v) (z : Nat) (s : Bank v) :
    (cmpCode m n t j b g u k).eval z s = cmpLit (m.eval z s) (n.eval z s) (t.eval z s)
      (j.eval z s) (b.eval z s) (g.eval z s) (u.eval z s) (k.eval z s) := by
  simp only [cmpCode, Expr.eval, eval_testCode, eval_rowCode]
  rfl

private def code (m n p a k : Expr v) : Expr v :=
  let h := (m+2).log + 1
  let w := h+h+1
  let step := 3+w+w
  let len := (m+m+m*m)*step
  let i := p/step
  let b := p%step
  let d := i-(m+m)
  .iteLt p len (.iteLt i (m+m) (rowCode w b 1 i 0)
    (cmpCode m n (d/m) (d%m) b (a/m) (a%m) k)) (.iteLt (p-len) m 1 0)

private theorem eval_indicator (a b : Expr v) (z : Nat) (s : Bank v) :
    (Expr.iteLt a b 1 0).eval z s = (decide (a.eval z s < b.eval z s)).toNat := by
  rw [Expr.eval]
  split
  · rw [decide_eq_true ‹_›]; rfl
  · rw [decide_eq_false ‹_›]; rfl

def quote : Quote matrix where
  code := code
  spec m n p a k z s := by
    rw [code, Expr.eval, Expr.eval, eval_rowCode, eval_cmpCode, eval_indicator]
    rfl

#print axioms quote

end CCV.DraftCursor.Front
