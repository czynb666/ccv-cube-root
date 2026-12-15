import CCV.IndexExpr.Costs
import CCV.MixedKernel.Row

namespace CCV.MixedRoots.Coeff
open IndexExpr MixedCoefficients
open IndexExpr.Form (named)
variable {v : Nat}

def mul (B : Form v) : Form v :=
  let p := Sizes.zdot (B+2) 1
  named (fun z s => Ports.mulN (B.val z s)) (p + p)

def plus (B : Form v) : Form v :=
  named (fun z s => Ports.plusN (B.val z s))
    (Sizes.zdot (B+2) 2 + Sizes.zdot (B+2) 1)

def neg (B : Form v) : Form v :=
  named (fun z s => Ports.negN (B.val z s)) (Sizes.sub (.ceil (B+2)) (B+2))

def minus (B : Form v) : Form v :=
  named (fun z s => MixedKernel.minusN (B.val z s)) (neg B + plus B)

def dot (B n : Form v) : Form v :=
  let factor := (B+2) + (B+2)
  let p := mul B
  let sum := ((Level.ceil n).span - 1) * plus B
  named (fun z s => MixedKernel.fdotN (B.val z s) (n.val z s))
    (factor + (n*p + (sum + p)))

/-- The denominator is a unit word at a specified bit position. Its gate
    count depends on the word width, not on the value of the power of two. -/
def grid (B k : Form v) : Form v :=
  let lit := (B+2) + (B+2)
  let load := Sizes.zsum (B+2) k + neg B
  named (fun z s => MixedKernel.gridN (B.val z s) (k.val z s))
    (lit + (lit + (Sizes.wires (B+2) + (load + (k+1)*load))))

def polar (B n : Form v) : Form v :=
  named (fun z s => MixedKernel.polarN (B.val z s) (n.val z s))
    (mul B + (dot B n + minus B))

def negative (B n : Form v) : Form v :=
  let p := mul B
  let a := plus B
  let jordan := (p + (dot B n + a)) + n * (p + (p + a))
  named (fun z s => MixedKernel.negativeN (B.val z s) (n.val z s))
    (jordan + (neg B + n * neg B))

def solve (B n : Form v) : Form v :=
  let p := mul B
  let lane := p + (minus B + p)
  named (fun z s => MixedKernel.mlinvFromN (B.val z s) (n.val z s))
    (polar B n + (p + n*lane))

/-- Both batches reuse the same determinant. The quadratic batch uses
    ordered pairs, including the diagonal. -/
def terms (B n : Form v) : Form v :=
  let entry := negative B n + solve B n
  named (fun z s => MixedKernel.termsN (B.val z s) (n.val z s))
    (n*entry + n*(n*entry))

def table (B n : Form v) : Form v :=
  let inv := mul B + n * (neg B + mul B)
  named (fun z s => MixedKernel.tableN (B.val z s) (n.val z s))
    (polar B n + (inv + terms B n))

def row (B k : Form v) : Form v :=
  named (fun z s => MixedKernel.rowN (B.val z s) (k.val z s))
    (grid B k + table B (k+1))

theorem eval_row (B k : Form v) (z : Nat) (s : Registers.Bank v) :
    (row B k).term.eval z s = MixedKernel.rowN (B.val z s) (k.val z s) :=
  (row B k).spec z s

#print axioms eval_row

end CCV.MixedRoots.Coeff
