import CCV.FullGraph.Circuit
import CCV.MixedRoots.Layout

namespace CCV.FullGraph.Shape
open IndexExpr Form
open MixedRoots

variable {v : Nat}

def costF (e : Nat) (m P k : Form v) : Form v :=
  let x := Front.inputs m P (k+1) + 2
  let a : Form v := ⟨x.term.powC e,fun z r => (x.val z r)^e,by
    intro z r; rw [Expr.eval_powC,x.spec]⟩
  named (fun z s => cost e (m.val z s) (P.val z s) (k.val z s))
    (a + Coeff.merge (MixedRoots.Shape.variables P (k+1)) (MixedRoots.Shape.precision P k) (Coeff.route m P k))

def strideF (e : Nat) (m P k : Form v) : Form v :=
  named (fun z s => stride e (m.val z s) (P.val z s) (k.val z s)) (costF e m P k + Step.step P k)

def origin (e : Nat) (m P k : Form v) : Form v :=
  named (fun z s => offset e (m.val z s) (P.val z s) (k.val z s))
    (Layout.front m P (k+1) + Front.boot m P (k+1) + MixedRoots.Shape.stages P * strideF e m P k)

def size (e : Nat) (m P k : Form v) := origin e m P k + Out.total P (k+1)

theorem eval_size (e : Nat) (m P k : Form v) (z : Nat) (s : Registers.Bank v) (hn : 3 ≤ k.val z s+1) :
    (size e m P k).term.eval z s = (graph hn e (m.val z s) (P.val z s)).size :=
  ((size e m P k).spec z s).trans (graph_size hn e (m.val z s) (P.val z s)).symm

def panel (m P N t j : Form v) : Form v :=
  let n := Front.patchSlots m P N
  let w := 17*P+5
  let cols := (10*P+5)*w
  let steps := Front.onZero P 0 (Level.bits (15+m+2*P+N)).h
  named (fun z s => MixedInput.pin (m.val z s) (P.val z s) (N.val z s) (t.val z s) (j.val z s))
    (Front.inputs m P N + (steps+1)*(cols*n) + (t*w+j)*n + (n-1))

#print axioms costF
#print axioms eval_size
#print axioms panel

end CCV.FullGraph.Shape
