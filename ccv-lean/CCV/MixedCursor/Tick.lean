import CCV.MixedCursor.Step
import CCV.SolveCursor.Main
import CCV.ScaleCursor.Main
import CCV.GridCursor.Main
import CCV.DivCursor.Main

namespace CCV.MixedCursor
open BuildCursor StageCursor IndexExpr
open MixedRoots

variable {z i : Nat}

def update (C : Clear) (S : Solver) (T : Tail) (P k : E) (x : Sys Fraction) (f : Wire) :=
  let y := Form.ofExpr P
  let a := Form.ofExpr k
  let w := (Shape.width y (a+1)).term
  codes C S T (Shape.coords y (a+1)).term (Shape.degree y (a+1)).term (Shape.precision y a).term
    (Shape.bits y (a+1)).term w x (split w f)

def beforeFlat (P k : Nat) (x : MixedBridge.Ports) (f : Sharing.Bus) :=
  let w := MixedSchedule.width P (k+1)
  MixedTail.codesB (MixedSchedule.coords P (k+1)) (MixedSchedule.degree P (k+1)) (MixedBridge.precision P k)
    (MixedSchedule.bits P (k+1)) w x (MixedBridge.wordsIn w f)

theorem update_models (C : Clear) (S : Solver) (T : Tail) (P k : E) {x X f F}
    (hx : PortsOK z i x X) (hf : BusOK z i f F) :
    Models z i (ColsOK z i) (update C S T P k x f) (beforeFlat (val z i P) (val z i k) X F) := by
  let y := Form.ofExpr P
  let a := Form.ofExpr k
  let w := Shape.width y (a+1)
  have h := codes_models C S T (Shape.coords y (a+1)).term (Shape.degree y (a+1)).term
    (Shape.precision y a).term (Shape.bits y (a+1)).term w.term hx (split_ok w.term hf)
  unfold val at h
  rw [(Shape.coords y (a+1)).spec,(Shape.degree y (a+1)).spec,(Shape.precision y a).spec,
    (Shape.bits y (a+1)).spec,w.spec] at h
  exact h

/-- Changing only an output view does not add a gate. The new address
    expression may use the query bit as a fresh bound variable. -/
def redirect {α β : Type} (p : Plan α) (out : E → β) : Plan β := fun b =>
  ⟨(p b).size,out b,(p b).emit⟩

theorem redirect_models {α β A B : Type} {R : α → A → Prop} {Q : β → B → Prop}
    {p : Plan α} {d : Sharing.Build A} {out : E → β} {view : A → B}
    (hp : Models z i R p d) (ho : ∀ b, Q (out b) (view (d (val z i b)).out)) :
    Models z i Q (redirect p out) (Sharing.seqB d fun x => Sharing.pureB (view x)) := by
  intro b
  refine ⟨(hp b).size,ho b,?_⟩
  intro q r hi hq
  change val z i q < (d (val z i b)).size at hq
  simp only [Sharing.seqB,ite_eq_left hq]
  exact (hp b).gate q r hi hq

def tickWith (C : Clear) (S : Solver) (T : Tail) (P k : E) (x : Sys Fraction) (f : Wire) : Plan Wire :=
  redirect (update C S T P k x f) (write P k)

theorem tickWith_models (C : Clear) (S : Solver) (T : Tail) (P k : E) {x X f F}
    (hx : PortsOK z i x X) (hf : BusOK z i f F) :
    Models z i (BusOK z i) (tickWith C S T P k x f) (MixedBridge.stepB (val z i P) (val z i k) X F) := by
  refine redirect_models (view := MixedBridge.flatten (MixedSchedule.width (val z i P) (val z i k+1)))
    (update_models C S T P k hx hf) ?_
  intro b
  change BusOK z i (write P k b) (MixedBridge.stepB (val z i P) (val z i k) X F (val z i b)).out
  rw [MixedBridge.step_out]
  exact write_ok z i P k b

def tick :=
  let A := AluCursor.alu
  let R := GridCursor.arithmetic
  tickWith (ScaleCursor.clear A (DivCursor.divider A) R) (SolveCursor.solver A) (ScaleCursor.tail A R)

theorem tick_models (P k : E) {x X f F} (hx : PortsOK z i x X) (hf : BusOK z i f F) :
    Models z i (BusOK z i) (tick P k x f) (MixedBridge.stepB (val z i P) (val z i k) X F) :=
  tickWith_models (ScaleCursor.clear AluCursor.alu (DivCursor.divider AluCursor.alu) GridCursor.arithmetic)
    (SolveCursor.solver AluCursor.alu) (ScaleCursor.tail AluCursor.alu GridCursor.arithmetic) P k hx hf

#print axioms update_models
#print axioms redirect_models
#print axioms tickWith_models
#print axioms tick_models

end CCV.MixedCursor
