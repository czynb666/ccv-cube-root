import CCV.MixedRoots.StepClear
import CCV.MixedRoots.Front
import CCV.MixedBridge.Step

namespace CCV.MixedRoots.Step
open IndexExpr Form
open Front (gridTwos)

variable {v : Nat}

def temp (m L b p w : Form v) : Form v :=
  let W := clearWidth (L*m) b
  let shift := p + 3*L + W * (2*(L*m))
  named (fun z s => MixedTail.temp (m.val z s) (L.val z s) (b.val z s) (p.val z s) (w.val z s))
    (shift + w + W + L + 2)

/-- Only the product-tree allocation and shift circuit depend on the scale here. -/
def scale (m L b p w : Form v) : Form v :=
  let W := temp m L b p w
  named (fun z s => MixedTail.scaleN (m.val z s) (L.val z s) (b.val z s) (p.val z s) (w.val z s))
    (prod W (.ceil (2*(L*m))) + Sizes.wires W)

def cell (m L b p w : Form v) : Form v :=
  let W := temp m L b p w
  named (fun z s => MixedTail.cellN (m.val z s) (L.val z s) (b.val z s) (p.val z s) (w.val z s))
    ((L+1) * scale m L b p w + (Sizes.zdot W (L+1) + gridTwos W))

def advance (m L b p w : Form v) : Form v :=
  named (fun z s => MixedTail.advanceN (m.val z s) (L.val z s) (b.val z s) (p.val z s) (w.val z s))
    (scale m L b p w + (Sizes.wires (temp m L b p w) + m * cell m L b p w))

def codes (m L b p w : Form v) : Form v :=
  named (fun z s => MixedTail.codesN (m.val z s) (L.val z s) (b.val z s) (p.val z s) (w.val z s))
    (run (L*m) b + advance m L b p w)

def step (P k : Form v) : Form v :=
  let N := k+1
  named (fun z s => MixedBridge.stepN (P.val z s) (k.val z s))
    (codes (Shape.coords P N) (Shape.degree P N) (Shape.precision P k)
      (Shape.bits P N) (Shape.width P N))

theorem eval_gridTwos (w : Form v) (z : Nat) (s : Registers.Bank v) :
    (gridTwos w).term.eval z s = Sharing.gridTwosN (w.val z s) := (gridTwos w).spec z s

theorem eval_codes (m L b p w : Form v) (z : Nat) (s : Registers.Bank v) :
    (codes m L b p w).term.eval z s =
      MixedTail.codesN (m.val z s) (L.val z s) (b.val z s) (p.val z s) (w.val z s) :=
  (codes m L b p w).spec z s

theorem eval_step (P k : Form v) (z : Nat) (s : Registers.Bank v) :
    (step P k).term.eval z s = MixedBridge.stepN (P.val z s) (k.val z s) :=
  (step P k).spec z s

theorem eval_step_size (P k : Form v) (z : Nat) (s : Registers.Bank v)
    (a : Nat) (x : MixedBridge.Ports) (src : Sharing.Bus) :
    (step P k).term.eval z s = (MixedBridge.stepB (P.val z s) (k.val z s) x src a).size :=
  (eval_step P k z s).trans (MixedBridge.step_size _ _ a x src).symm

#print axioms eval_gridTwos
#print axioms eval_codes
#print axioms eval_step
#print axioms eval_step_size

end CCV.MixedRoots.Step
