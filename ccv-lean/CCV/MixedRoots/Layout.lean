import CCV.MixedRoots.Coeff
import CCV.MixedRoots.Step
import CCV.MixedRoots.Out
import CCV.MixedGraph.Raw

namespace CCV.MixedRoots
open IndexExpr

variable {k v : Nat}

/-- First address after the last iteration, before routing the final tape. -/
def origin (m P k : Nat) :=
  (MixedInput.circuit m P (k+1)).size + MixedBoot.cost m P (k+1) + MixedBridge.roundsN m P k

theorem graph_extent (hn : 3 ≤ k+1) (m P : Nat) :
    (MixedGraph.graph hn m P).size = origin m P k + MixedOut.totalN P (k+1) := by
  rw [(MixedGraph.graph_size hn m P).2, MixedGraph.gates, origin,
    (MixedInput.resources m P (k+1)).2.1, Nat.add_assoc _ (MixedBridge.roundsN ..),
    Nat.add_assoc _ (MixedBoot.cost ..)]

theorem archive_eq (hn : 3 ≤ k+1) (m P : Nat) :
    ∃ src, MixedGraph.outputs hn m P =
      (MixedOut.outputB P k (MixedInput.pin m P (k+1)) src (origin m P k)).out := by
  simp only [MixedGraph.outputs, MixedGraph.body, Sharing.seqB,
    MixedBoot.bank_size, MixedBridge.rounds_size, origin]
  exact ⟨_, rfl⟩

theorem flag_eq (hn : 3 ≤ k+1) (m P : Nat) :
    (MixedGraph.outputs hn m P).flag = MixedInput.flag m P (k+1) := by
  obtain ⟨_,h⟩ := archive_eq hn m P
  rw [h]
  rfl

theorem kind_eq (hn : 3 ≤ k+1) (m P i : Nat) (t : Option Model.Kind) :
    ((MixedGraph.outputs hn m P).row i).kind t =
      Out.addr P (k+1) (origin m P k) i (Out.kindCol t) := by
  obtain ⟨_,h⟩ := archive_eq hn m P
  rw [h, Out.kind_addr]

theorem value_eq (hn : 3 ≤ k+1) (m P i : Nat) (x : Option (Model.Val (k+1))) :
    ((MixedGraph.outputs hn m P).row i).value x =
      Out.addr P (k+1) (origin m P k) i (Out.valueCol x) := by
  obtain ⟨_,h⟩ := archive_eq hn m P
  rw [h, Out.value_addr]

namespace Layout
open Form

def front (m P N : Form v) : Form v :=
  named (fun z s => (MixedInput.circuit (m.val z s) (P.val z s) (N.val z s)).size)
    (Front.inputs m P N + Front.cost m P N)

def iterations (m P k j : Form v) : Form v :=
  j * (Coeff.produce m P k + Step.step P k)

def rounds (m P k : Form v) : Form v :=
  named (fun z s => MixedBridge.roundsN (m.val z s) (P.val z s) (k.val z s))
    (iterations m P k (Shape.stages P))

def gates (m P k : Form v) : Form v :=
  named (fun z s => MixedGraph.gates (m.val z s) (P.val z s) (k.val z s))
    (Front.boot m P (k+1) + (rounds m P k + Out.total P (k+1)))

def startOut (m P k : Form v) : Form v :=
  named (fun z s => origin (m.val z s) (P.val z s) (k.val z s))
    (front m P (k+1) + Front.boot m P (k+1) + rounds m P k)

def size (m P k : Form v) : Form v := startOut m P k + Out.total P (k+1)

theorem eval_boot_size (m P k : Form v) (z : Nat) (s : Registers.Bank v)
    (hn : 3 ≤ k.val z s + 1) (src : Sharing.Bus) (a : Nat) :
    (Front.boot m P (k+1)).term.eval z s = (MixedBoot.bankB hn (m.val z s) (P.val z s) src a).size :=
  (Front.eval_boot ..).trans (MixedBoot.bank_size hn _ _ src a).symm

private theorem loop_size (m P k j a : Nat) (raw src : Sharing.Bus) (panel : RowLayout.Grid) :
    (MixedBridge.loop P k (MixedBridge.produce m P k raw panel) src j a).size =
      j * (MixedBridge.produceN m P k + MixedBridge.stepN P k) := by
  induction j with
  | zero => rw [Nat.zero_mul]; rfl
  | succ j ih =>
    simp only [MixedBridge.loop, Sharing.seqB, ih, MixedBridge.produce_size,
      MixedBridge.step_size, Nat.succ_mul]

theorem eval_iterations (m P k j : Form v) (z : Nat) (s : Registers.Bank v)
    (a : Nat) (raw src : Sharing.Bus) (panel : RowLayout.Grid) :
    (iterations m P k j).term.eval z s =
      (MixedBridge.loop (P.val z s) (k.val z s)
        (MixedBridge.produce (m.val z s) (P.val z s) (k.val z s) raw panel) src (j.val z s) a).size :=
  ((iterations m P k j).spec z s).trans (loop_size _ _ _ _ _ raw src panel).symm

theorem eval_rounds (m P k : Form v) (z : Nat) (s : Registers.Bank v)
    (a : Nat) (raw src : Sharing.Bus) (panel : RowLayout.Grid) :
    (rounds m P k).term.eval z s =
      (MixedBridge.roundsB (m.val z s) (P.val z s) (k.val z s) raw panel src a).size :=
  ((rounds m P k).spec z s).trans (MixedBridge.rounds_size _ _ _ a raw src panel).symm

theorem eval_output_size (P k : Form v) (z : Nat) (s : Registers.Bank v)
    (a : Nat) (src : Sharing.Bus) (panel : RowLayout.Grid) :
    (Out.total P (k+1)).term.eval z s =
      (MixedOut.outputB (P.val z s) (k.val z s) panel src a).size :=
  (Out.eval_total ..).trans (MixedOut.output_size _ _ panel src a).symm

theorem eval_body (m P k : Form v) (z : Nat) (s : Registers.Bank v) (hn : 3 ≤ k.val z s + 1)
    (a : Nat) : (gates m P k).term.eval z s = (MixedGraph.body hn (m.val z s) (P.val z s) a).size :=
  ((gates m P k).spec z s).trans (MixedGraph.body_size hn _ _ a).symm

theorem eval_startOut (m P k : Form v) (z : Nat) (s : Registers.Bank v) :
    (startOut m P k).term.eval z s = origin (m.val z s) (P.val z s) (k.val z s) :=
  (startOut m P k).spec z s

theorem eval_size (m P k : Form v) (z : Nat) (s : Registers.Bank v) (hn : 3 ≤ k.val z s + 1) :
    (size m P k).term.eval z s = (MixedGraph.graph hn (m.val z s) (P.val z s)).size :=
  ((size m P k).spec z s).trans (graph_extent hn _ _).symm

end Layout

def graphSize (m P k : Expr v) : Expr v := (Layout.size (.ofExpr m) (.ofExpr P) (.ofExpr k)).term

theorem eval_graphSize (m P k : Expr v) (z : Nat) (s : Registers.Bank v) (hn : 3 ≤ k.eval z s + 1) :
    (graphSize m P k).eval z s = (MixedGraph.graph hn (m.eval z s) (P.eval z s)).size :=
  Layout.eval_size (.ofExpr m) (.ofExpr P) (.ofExpr k) z s hn

#print axioms graph_extent
#print axioms archive_eq
#print axioms flag_eq
#print axioms kind_eq
#print axioms value_eq
#print axioms Layout.eval_boot_size
#print axioms Layout.eval_iterations
#print axioms Layout.eval_rounds
#print axioms Layout.eval_output_size
#print axioms Layout.eval_body
#print axioms eval_graphSize

end CCV.MixedRoots
