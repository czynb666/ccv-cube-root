import CCV.MixedCursor.Ends
import CCV.MixedRoots.Step

namespace CCV.MixedCursor
open BuildCursor StageCursor IndexExpr
open MixedRoots

variable (C : Clear) (S : Solver) (T : Tail)
variable {z i : Nat}

def solve (m n b : E) (p : Sys Fraction) : Plan (Wire × Cols) :=
  let H := (Step.clearBits (.ofExpr n) (.ofExpr b)).term
  chain (C.clear m n b p) fun x => chain (S.compact m n H x.2) fun y => skip (x.1,y)

theorem solve_models (m n b : E) {p P} (hp : PortsOK z i p P) :
    Models z i (Both (BusOK z i) (ColsOK z i)) (solve C S m n b p)
      (MixedClear.runB (val z i m) (val z i n) (val z i b) P) := by
  let H := (Step.clearBits (.ofExpr n) (.ofExpr b)).term
  have he : val z i H = MixedBridge.bits (val z i n) (val z i b) :=
    (Step.clearBits (.ofExpr n) (.ofExpr b)).spec z (arg i)
  unfold solve MixedClear.runB
  rw [← he]
  refine (C.models m n b hp).chain fun x X hx => ?_
  exact (S.models m n H hx.2).chain fun _ _ hy => skip_models ⟨hx.1,hy⟩

def codes (m L b p w : E) (a : Sys Fraction) (f : Cols) : Plan Cols :=
  chain (solve C S m (L*m) b a) fun x => T.advance m L b p w x.1 x.2 f

theorem codes_models (m L b p w : E) {a A f F} (ha : PortsOK z i a A) (hf : ColsOK z i f F) :
    Models z i (ColsOK z i) (codes C S T m L b p w a f)
      (MixedTail.codesB (val z i m) (val z i L) (val z i b) (val z i p) (val z i w) A F) := by
  unfold codes MixedTail.codesB
  exact (solve_models C S m (L*m) b ha).chain fun _ _ hx => T.models m L b p w hx.1 hx.2 hf

def split (w : E) (x : Wire) : Cols := fun j => rewire x ((j*w).wk + .var 0)

theorem split_ok (w : E) {x X} (hx : BusOK z i x X) : ColsOK z i (split w x) (MixedBridge.wordsIn (val z i w) X) := by
  intro j
  apply hx.rewire
  intro t
  exact congrArg (· + t) (wk z i t (j*w))

private theorem grid_pin (a w t : Nat) :
    a+(Sharing.gridTwosN w-(2*w+1)*15)+t*15+14 = Sharing.gridRoot a w t := by
  simp only [Sharing.gridRoot,Sharing.gridTwosN,Sharing.packN,Sharing.negateN,Sharing.chooseN,
    Sharing.root,show Sharing.slots 3 = 15 from rfl]
  omega

private def port {v : Nat} (m L b p w s j t : Form v) : Form v :=
  let W := Step.temp m L b p w
  let x := s + Step.scale m L b p w + Sizes.wires W + j * Step.cell m L b p w
  let a := x + (L+1)*Step.scale m L b p w + Sizes.zdot W (L+1)
  Form.named (fun z r => MixedTail.ports (m.val z r) (L.val z r) (b.val z r) (p.val z r)
    (w.val z r) (s.val z r) (j.val z r) (t.val z r))
    (a + (MixedRoots.Front.gridTwos W - (2*W+1)*15) + t*15 + 14)
    (fun z r => grid_pin (a.val z r) (W.val z r) (t.val z r))

/-- Direct indexing of the new flattened tape. The argument is the bit
    number, so its quotient and remainder must retain this inner binder. -/
def write (P k s : E) : Wire :=
  let y := Form.ofExpr P.wk
  let a := Form.ofExpr k.wk
  let w := Shape.width y (a+1)
  let n := Shape.variables y (a+1)
  let b := Shape.precision y a
  let head := Form.ofExpr s.wk + Step.run n b
  (port (Shape.coords y (a+1)) (Shape.degree y (a+1)) b (Shape.bits y (a+1)) w head
    (.ofExpr (.var 0 / w.term)) (.ofExpr (.var 0 % w.term))).term

theorem write_ok (z i : Nat) (P k s : E) :
    BusOK z i (write P k s) (MixedBridge.stepOut (val z i P) (val z i k) (val z i s)) := by
  intro t
  let y := Form.ofExpr P.wk
  let a := Form.ofExpr k.wk
  let w := Shape.width y (a+1)
  let n := Shape.variables y (a+1)
  let b := Shape.precision y a
  let head := Form.ofExpr s.wk + Step.run n b
  let r := push t (arg i)
  have hw := w.spec z r
  have h := (port (Shape.coords y (a+1)) (Shape.degree y (a+1)) b (Shape.bits y (a+1)) w head
    (.ofExpr (.var 0 / w.term)) (.ofExpr (.var 0 % w.term))).spec z r
  refine h.trans ?_
  change MixedTail.ports _ _ _ _ _ _ (t / w.term.eval z r) (t % w.term.eval z r) = _
  rw [hw]
  change MixedBridge.stepOut (wireVal z i P.wk t) (wireVal z i k.wk t) (wireVal z i s.wk t) t = _
  rw [wk,wk,wk]

#print axioms solve_models
#print axioms codes_models
#print axioms split_ok
#print axioms write_ok

end CCV.MixedCursor
