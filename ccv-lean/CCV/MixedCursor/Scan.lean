import CCV.MixedCursor.Merge
import CCV.MixedCursor.Tick
import CCV.FullGraph.Shape
import CCV.BuildCursor.Scan

namespace CCV.MixedCursor
open BuildCursor IndexExpr
open FullGraph.Shape (costF strideF)

variable (L : Lookup) (e : Nat) {z i : Nat} {p : Panel} {Q : RowLayout.Grid} {x : Wire} {X : Sharing.Bus}

def sizeE (m P k : E) := (costF e (.ofExpr m) (.ofExpr P) (.ofExpr k)).term
def strideE (m P k : E) := (strideF e (.ofExpr m) (.ofExpr P) (.ofExpr k)).term
def stepsE (P : E) := (MixedRoots.Shape.stages (.ofExpr P)).term

theorem val_size (m P k : E) : val z i (sizeE e m P k) = FullGraph.cost e (val z i m) (val z i P) (val z i k) :=
  (costF e (.ofExpr m) (.ofExpr P) (.ofExpr k)).spec z (arg i)

theorem val_stride (m P k : E) : val z i (strideE e m P k) = FullGraph.stride e (val z i m) (val z i P) (val z i k) :=
  (strideF e (.ofExpr m) (.ofExpr P) (.ofExpr k)).spec z (arg i)

theorem val_steps (P : E) : val z i (stepsE P) = MixedSchedule.stages (val z i P) :=
  (MixedRoots.Shape.stages (.ofExpr P)).spec z (arg i)

def move (m P k : E) (y : Panel) (j : E) (f : Wire) :=
  chain (produce L e m P k j y f) fun a => tick P k a f

def advance (m P k : Nat) (panel : RowLayout.Grid) (j : Nat) (f : Sharing.Bus) :=
  Sharing.seqB (FullGraph.produce e m P k panel j f) fun a => MixedBridge.stepB P k a f

theorem move_models (m P k j : E) (hn : 3 ≤ val z i k+1) (hp : PanelOK z i p Q) (hx : BusOK z i x X) :
    Models z i (BusOK z i) (move L e m P k p j x)
      (advance e (val z i m) (val z i P) (val z i k) Q (val z i j) X) := by
  unfold move advance
  exact (produce_models L e m P k j hn hp hx).chain fun _ _ ha => tick_models P k ha hx

def series (m P k : Nat) (y : RowLayout.Grid) (f : Sharing.Bus) :=
  MixedBridge.loop P k (FullGraph.produce e m P k y) f

theorem rounds (m P k : Nat) (y : RowLayout.Grid) (f : Sharing.Bus) :
    Rounds (series e m P k y f) (advance e m P k y) (FullGraph.stride e m P k) := by
  refine ⟨fun _ => rfl,?_⟩
  intro j a b
  simp only [advance,Sharing.seqB,FullGraph.produce_size,MixedBridge.step_size,FullGraph.stride]

theorem series_out (m P k : Nat) (y : RowLayout.Grid) (f : Sharing.Bus) (b t : Nat) :
    (series e m P k y f t b).out = if t < 1 then f else MixedBridge.stepOut P k
      (b+(t-1)*FullGraph.stride e m P k+FullGraph.cost e m P k) := by
  cases t with
  | zero => rfl
  | succ t =>
    rw [(rounds e m P k y f).step,ite_eq_right (by omega),Nat.add_sub_cancel]
    simp only [advance,Sharing.seqB,FullGraph.produce_size,MixedBridge.step_out,series,FullGraph.prefix_size]

def saved (m P k : E) (x : Wire) (b j : E) : Wire :=
  switch j 1 x (write P k (b+(j-1)*strideE e m P k+sizeE e m P k))

theorem saved_ok (m P k b j : E) (Q : RowLayout.Grid) (hx : BusOK z i x X) :
    BusOK z i (saved e m P k x b j)
      (series e (val z i m) (val z i P) (val z i k) Q X (val z i j) (val z i b)).out := by
  have h := switch_ok j 1 hx (write_ok z i P k (b+(j-1)*strideE e m P k+sizeE e m P k))
  have he : val z i (b+(j-1)*strideE e m P k+sizeE e m P k) =
      val z i b+(val z i j-1)*FullGraph.stride e (val z i m) (val z i P) (val z i k)+
        FullGraph.cost e (val z i m) (val z i P) (val z i k) := by
    change val z i b+(val z i j-1)*val z i (strideE e m P k)+val z i (sizeE e m P k) = _
    rw [val_stride,val_size]
  rw [he] at h
  rw [series_out]
  exact h

def iterate (m P k : E) (y : Panel) (f : Wire) :=
  scan (strideE e m P k) (stepsE P) (skip f) (move L e m P k y) (saved e m P k f)

theorem iterate_models (m P k : E) (hn : 3 ≤ val z i k+1) (hp : PanelOK z i p Q) (hx : BusOK z i x X) :
    Models z i (BusOK z i) (iterate L e m P k p x) (FullGraph.rounds e (val z i m) (val z i P) (val z i k) Q X) := by
  have hr := rounds e (val z i m) (val z i P) (val z i k) Q X
  rw [← val_stride e m P k] at hr
  unfold FullGraph.rounds
  rw [← val_steps P]
  exact scan_models (k := stepsE P) hr (skip_models hx)
    (fun b t _ => saved_ok e m P k b t Q hx) (fun t _ _ _ h => move_models L e m P k t hn hp h)

#print axioms move_models
#print axioms series_out
#print axioms saved_ok
#print axioms iterate_models

end CCV.MixedCursor
