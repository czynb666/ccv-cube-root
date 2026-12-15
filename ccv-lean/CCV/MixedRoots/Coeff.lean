import CCV.MixedRoots.CoeffKernel
import CCV.MixedRoots.Front
import CCV.MixedBridge.Produce

namespace CCV.MixedRoots.Coeff
open IndexExpr Form
variable {v : Nat}

def probe (m P N : Form v) : Form v :=
  named (fun z s => MixedProbe.cost (m.val z s) (P.val z s) (N.val z s)) (Front.patchSlots m P N)

def entry (m P k : Form v) : Form v :=
  let word := (Shape.precision P k + 2) * probe m P (k+1)
  named (fun z s => MixedStatic.entryN (m.val z s) (P.val z s) (k.val z s)) (word + word)

def static (m P k : Form v) : Form v :=
  let n := Shape.variables P (k+1)
  named (fun z s => MixedStatic.staticN (m.val z s) (P.val z s) (k.val z s))
    (Front.onZero P 2 (2 + n*((n+1)*entry m P k)))

def kernel (P k : Form v) : Form v :=
  let B := Shape.precision P k
  let guard := 2 + (k+1) * Sizes.choose (Shape.width P (k+1))
  let mask := Sizes.choose (B+2)
  named (fun z s => MixedInvRoute.kernelN (P.val z s) (k.val z s))
    (guard + (row B k + (mask + mask)))

def route (m P k : Form v) : Form v :=
  named (fun z s => MixedInvRoute.routeN (m.val z s) (P.val z s) (k.val z s))
    (Front.onZero P 2 (probe m P (k+1) + kernel P k))

def merge (n B N : Form v) : Form v :=
  named (fun z s => MixedBridge.Merge.count (n.val z s) (B.val z s) (N.val z s))
    (n*(n*(N + plus B)) + n*(n*(n*N)))

/-- Empty records change the two emitters to two gates each, but the
    merge still runs on the padded variable space. -/
def produce (m P k : Form v) : Form v :=
  named (fun z s => MixedBridge.produceN (m.val z s) (P.val z s) (k.val z s))
    (static m P k + merge (Shape.variables P (k+1)) (Shape.precision P k) (route m P k))

theorem eval_probe (m P N : Form v) (z : Nat) (s : Registers.Bank v) :
    (probe m P N).term.eval z s = MixedProbe.cost (m.val z s) (P.val z s) (N.val z s) :=
  (probe m P N).spec z s

theorem eval_static (m P k : Form v) (z : Nat) (s : Registers.Bank v) :
    (static m P k).term.eval z s = MixedStatic.staticN (m.val z s) (P.val z s) (k.val z s) :=
  (static m P k).spec z s

theorem eval_kernel (P k : Form v) (z : Nat) (s : Registers.Bank v) :
    (kernel P k).term.eval z s = MixedInvRoute.kernelN (P.val z s) (k.val z s) :=
  (kernel P k).spec z s

theorem eval_route (m P k : Form v) (z : Nat) (s : Registers.Bank v) :
    (route m P k).term.eval z s = MixedInvRoute.routeN (m.val z s) (P.val z s) (k.val z s) :=
  (route m P k).spec z s

theorem eval_merge (n B N : Form v) (z : Nat) (s : Registers.Bank v) :
    (merge n B N).term.eval z s = MixedBridge.Merge.count (n.val z s) (B.val z s) (N.val z s) :=
  (merge n B N).spec z s

theorem eval_produce (m P k : Form v) (z : Nat) (s : Registers.Bank v) :
    (produce m P k).term.eval z s = MixedBridge.produceN (m.val z s) (P.val z s) (k.val z s) :=
  (produce m P k).spec z s

theorem eval_produce_empty (m P k : Form v) (z : Nat) (s : Registers.Bank v) (hP : P.val z s = 0) :
    (produce m P k).term.eval z s = 2 + MixedBridge.Merge.count
      (MixedSchedule.variables 0 (k.val z s + 1)) (MixedBridge.precision 0 (k.val z s)) 2 := by
  rw [eval_produce, hP]
  rfl

theorem produce_size (m P k : Form v) (z : Nat) (s : Registers.Bank v) (j a : Nat)
    (raw src : Sharing.Bus) (panel : RowLayout.Grid) :
    (produce m P k).term.eval z s =
      (MixedBridge.produce (m.val z s) (P.val z s) (k.val z s) raw panel j src a).size :=
  (eval_produce m P k z s).trans (MixedBridge.produce_size _ _ _ j a raw src panel).symm

#print axioms eval_probe
#print axioms eval_static
#print axioms eval_kernel
#print axioms eval_route
#print axioms eval_merge
#print axioms eval_produce
#print axioms eval_produce_empty
#print axioms produce_size

end CCV.MixedRoots.Coeff
