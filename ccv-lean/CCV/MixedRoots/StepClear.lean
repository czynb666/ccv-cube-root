import CCV.IndexExpr.Costs
import CCV.MixedClear.Build

namespace CCV.MixedRoots.Step
open IndexExpr Form

variable {v : Nat}

def workWidth (n H : Form v) : Form v :=
  named (fun z s => MixedDag.workWidth (n.val z s) (H.val z s))
    ((Level.ceil n).span * (2*H + 2*n + 4) + H + n + 2)

/-- One coefficient matrix followed by the doubling loop and a final matrix-vector product. -/
def passCost (W n : Form v) : Form v :=
  let add := Sizes.add (.ceil W) W
  let dot := Sizes.zdot W n
  let matrix := n * (n * (n * add + (dot + add)))
  let dbl := n * (n * (dot + (dot + (Sizes.wires W + add))))
  named (fun z s => MixedDag.passN (W.val z s) (n.val z s))
    (matrix + ((W + n.rounds * dbl) + n * dot))

def solve (n H : Form v) : Form v :=
  let W := workWidth n H
  named (fun z s => MixedDag.solveN (n.val z s) (H.val z s))
    (W + (n+1).rounds * passCost W n)

def clearBits (n b : Form v) : Form v :=
  let den := (b + (b + b*n)*n)*n
  let coef := b + (den + den * (2*n+1))
  named (fun z s => MixedBridge.bits (n.val z s) (b.val z s))
    ((2*n+1) * (coef + n + n + 2))

def clearWidth (n b : Form v) : Form v :=
  named (fun z s => MixedClear.width (n.val z s) (b.val z s)) (clearBits n b + 2)

/-- Two shared literals and one unsigned multiply at each internal node. -/
def prod (W : Form v) (t : Level v) : Form v :=
  named (fun z s => MixedClear.prodN (W.val z s) (t.h.val z s))
    (2 + (t.span - 1) * Sizes.times (.ceil (2*W)) W)

def common (n b : Form v) : Form v :=
  let C := prod (clearWidth n b) (.ceil (n+1))
  named (fun z s => MixedClear.commonN (n.val z s) (b.val z s))
    (n * ((n+1)*C + C) + C)

/-- The last multiplication uses sign extension to a double word, unlike the product tree. -/
def lane (n b : Form v) : Form v :=
  let W := clearWidth n b
  let H := Level.ceil (2*W)
  let signedMul := (2*W) * (1+2*W) + Sizes.tree H H (2*W)
  named (fun z s => MixedClear.laneN (n.val z s) (b.val z s))
    (Sizes.wires W + (Sizes.divide W + (prod W (.ceil (2*n+2)) + signedMul)))

def clear (n b : Form v) : Form v :=
  let u := n * lane n b
  let a := n * u
  named (fun z s => MixedClear.clearN (n.val z s) (b.val z s))
    (common n b + (u + (a + n*a)))

def run (n b : Form v) : Form v :=
  named (fun z s => MixedClear.runN (n.val z s) (b.val z s))
    (clear n b + solve n (clearBits n b))

theorem eval_solve (n H : Form v) (z : Nat) (s : Registers.Bank v) :
    (solve n H).term.eval z s = MixedDag.solveN (n.val z s) (H.val z s) :=
  (solve n H).spec z s

theorem eval_run (n b : Form v) (z : Nat) (s : Registers.Bank v) :
    (run n b).term.eval z s = MixedClear.runN (n.val z s) (b.val z s) :=
  (run n b).spec z s

#print axioms eval_solve
#print axioms eval_run

end CCV.MixedRoots.Step
