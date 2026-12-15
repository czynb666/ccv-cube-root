import CCV.IndexExpr.Value
import CCV.MixedBridge.IntegerTick

namespace CCV.MixedRoots.Shape
open IndexExpr Form

variable {v : Nat}

def pad (P : Form v) : Form v :=
  named (fun z s => MixedSchedule.pad (P.val z s)) (greatest 1 (17*P))

def stages (P : Form v) : Form v :=
  named (fun z s => MixedSchedule.stages (P.val z s)) (4096 * Sizes.blocks P)

def coords (P N : Form v) : Form v :=
  named (fun z s => MixedSchedule.coords (P.val z s) (N.val z s)) (pad P * N)

def ell (P N : Form v) : Form v :=
  named (fun z s => MixedSchedule.ell (P.val z s) (N.val z s))
    (coords P N + N + stages P + 8).rounds

def bits (P N : Form v) : Form v :=
  named (fun z s => MixedSchedule.bits (P.val z s) (N.val z s))
    (8 * (stages P + ell P N + 4))

/-- Only the power at the rounded logarithm is needed, not the grid itself. -/
def degree (P N : Form v) : Form v :=
  named (fun z s => MixedSchedule.degree (P.val z s) (N.val z s))
    ((Level.ceil (bits P N)).span - 1)

def width (P N : Form v) : Form v :=
  named (fun z s => MixedSchedule.width (P.val z s) (N.val z s))
    (bits P N + (stages P + 4) + 2)

def variables (P N : Form v) : Form v :=
  named (fun z s => MixedSchedule.variables (P.val z s) (N.val z s))
    (degree P N * coords P N)

private def dot (n b c : Form v) : Form v :=
  named (fun z s => MixedCoefficients.dotBits (n.val z s) (b.val z s) (c.val z s))
    ((n + (n + 0 + 1)) + (b + c + 1)*n)

private def det (n b : Form v) : Form v := b + b + dot n b b + 1
private def inv (n b : Form v) : Form v := det n b + b

private def label (n b : Form v) : Form v :=
  let raw := (n+2) + (n+2) + 1
  let lc := inv n (raw + 1) + 1
  named (fun z s => MixedCoefficients.labelBits (n.val z s) (b.val z s))
    ((b+1)*n + dot n (n+1) b + lc + (b+b+raw+1))

private def kernel (n b c d : Form v) : Form v :=
  let j := c + d + dot n c d + 1 + (d + c)
  let a := b + j + dot n b j + 1 + det n b
  named (fun z s => MixedCoefficients.kernelBits (n.val z s) (b.val z s) (c.val z s) (d.val z s))
    (j + (a + b) + 1 + b)

def entryBits (k p b h : Form v) : Form v :=
  let n := k+1
  let u := k+b+p
  let w := k+0+0
  let l := label n w
  named (fun z s => MixedCoefficients.entryBits (k.val z s) (p.val z s) (b.val z s) (h.val z s))
    (4*h + (l+l+1) + kernel n u w (inv n u) + kernel n u w w)

def precision (P k : Form v) : Form v :=
  named (fun z s => MixedBridge.precision (P.val z s) (k.val z s))
    (entryBits k (bits P (k+1)) (width P (k+1)) (stages P))

theorem eval_variables (P N : Form v) (z : Nat) (s : Registers.Bank v) :
    (variables P N).term.eval z s = MixedSchedule.variables (P.val z s) (N.val z s) :=
  (variables P N).spec z s

theorem eval_precision (P k : Form v) (z : Nat) (s : Registers.Bank v) :
    (precision P k).term.eval z s = MixedBridge.precision (P.val z s) (k.val z s) :=
  (precision P k).spec z s

#print axioms eval_variables
#print axioms eval_precision

end CCV.MixedRoots.Shape
