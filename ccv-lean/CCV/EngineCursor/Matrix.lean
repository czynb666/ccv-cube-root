import CCV.EngineCursor.Base

namespace CCV.EngineCursor
open StageCursor BuildCursor IndexExpr SeriesDag

private def pickSize (W : Form 1) : Form 1 :=
  let c := Sizes.choose W
  Form.named (fun z s => imatPickN (W.val z s)) (c + (c + (c + c)))

private def rowSize (W m : Form 1) : Form 1 :=
  Form.named (fun z s => imatRowN (W.val z s) (m.val z s))
    (Sizes.wires W + (Sizes.sub (.ceil W) W + m * pickSize W))

private def cellSize (W m : Form 1) : Form 1 :=
  let dot := Sizes.zdot W m
  Form.named (fun z s => dblCellN (W.val z s) (m.val z s))
    (dot + (dot + (Sizes.wires W + Sizes.add (.ceil W) W)))

variable (a : StageCursor.Alu) {z i : Nat}

private def imatPick (W : E) (p : Masks) (u v : E) (zero unit neg x y : Wire) : Plan Wire :=
  chain (a.choose W (p.inv u v) neg zero) fun other =>
  chain (a.choose W (p.lhs u v) unit y) fun withRight =>
  chain (a.choose W (p.lhs u v) x other) fun noRight =>
  a.choose W (p.rhs u v) withRight noRight

private theorem imatPick_models (W u v : E) {p P zero Z unit U neg N x X y Y}
    (hp : MasksOK z i p P) (hz : BusOK z i zero Z) (hu : BusOK z i unit U)
    (hn : BusOK z i neg N) (hx : BusOK z i x X) (hy : BusOK z i y Y) :
    Models z i (BusOK z i) (imatPick a W p u v zero unit neg x y)
      (imatPickB (val z i W) P (val z i u) (val z i v) Z U N X Y) := by
  have hi := hp.inv u v
  have hl := hp.lhs u v
  have hr := hp.rhs u v
  unfold PinOK at hi hl hr
  unfold imatPick imatPickB
  rw [← hi, ← hl, ← hr]
  refine (a.choose_models W (p.inv u v) hn hz).chain fun _ _ ho => ?_
  refine (a.choose_models W (p.lhs u v) hu hy).chain fun _ _ hwith => ?_
  refine (a.choose_models W (p.lhs u v) hx ho).chain fun _ _ hno => ?_
  exact a.choose_models W (p.rhs u v) hwith hno

private def imatRow (W B m : E) (p : Masks) (q : Cols) (zero unit neg : Wire) (u : E) : Plan Cols :=
  chain (a.low W B (q u)) fun x =>
  chain (a.sub (Level.ceil (.ofExpr W)).pow W unit x) fun y =>
  tabulate m (pickSize (.ofExpr W)).term fun v => imatPick a W p u v zero unit neg x y

private theorem imatRow_models (W B m u : E) {p P q Q zero Z unit U neg N}
    (hp : MasksOK z i p P) (hq : ColsOK z i q Q) (hz : BusOK z i zero Z)
    (hu : BusOK z i unit U) (hn : BusOK z i neg N) :
    Models z i (ColsOK z i) (imatRow a W B m p q zero unit neg u)
      (imatRowB (val z i W) (val z i B) (val z i m) P Q Z U N (val z i u)) := by
  unfold imatRow imatRowB
  refine (a.low_models W B (hq u)).chain fun _ _ hx => ?_
  refine (a.sub_models W ((Level.ceil (.ofExpr W)).spec z (arg i)) hu hx).chain fun _ _ hy => ?_
  have hc : val z i (pickSize (.ofExpr W)).term = imatPickN (val z i W) :=
    (pickSize (.ofExpr W)).spec z (arg i)
  rw [← hc]
  exact tabulate_models (fun v => imatPick_models a W u v hp hz hu hn hx hy) (fun _ _ _ => hc.symm)

def imat (l : Literals) (B m : E) (p : Masks) (q : Cols) : Plan (Grid × Grid) :=
  let W := w B m
  chain (l.zero W) fun zero =>
  chain (l.pos W B) fun unit =>
  chain (l.neg W B) fun neg =>
  chain (tabulate m (rowSize (.ofExpr W) (.ofExpr m)).term (imatRow a W B m p q zero unit neg)) fun A =>
  skip (A, fun u v => pickEq u v unit zero)

theorem imat_models (l : Literals) (B m : E) {p P q Q} (hp : MasksOK z i p P)
    (hq : ColsOK z i q Q) : Models z i (PairOK z i) (imat a l B m p q)
      (imatB (val z i B) (val z i m) P Q) := by
  dsimp only [imat, imatB]
  rw [← val_w z i B m]
  let W := w B m
  refine (l.zero_models W).chain fun _ _ hz => ?_
  refine (l.pos_models W B).chain fun _ _ hu => ?_
  refine (l.neg_models W B).chain fun _ _ hn => ?_
  have hr : val z i (rowSize (.ofExpr W) (.ofExpr m)).term = imatRowN (val z i W) (val z i m) :=
    (rowSize (.ofExpr W) (.ofExpr m)).spec z (arg i)
  rw [← hr]
  refine Models.chain (R := GridOK z i) ?_ ?_
  · exact tabulate_models (fun u => imatRow_models a W B m u hp hq hz hu hn) (fun _ _ _ => hr.symm)
  · exact fun _ _ hA => skip_models ⟨hA, fun u v => pickEq_ok u v hu hz⟩

private def dblCell (W m k : E) (p s : Grid) (u v : E) : Plan (Wire × Wire) :=
  chain (a.zdot W m (p u) (fun t => p t v)) fun pp =>
  chain (a.zdot W m (p u) (fun t => s t v)) fun ps =>
  chain (a.push W k (s u v)) fun t =>
  chain (a.add (Level.ceil (.ofExpr W)).pow W t ps) fun sum =>
  skip (pp, sum)

private theorem dblCell_models (W m k u v : E) {p P s S} (hp : GridOK z i p P) (hs : GridOK z i s S) :
    Models z i (Both (BusOK z i) (BusOK z i)) (dblCell a W m k p s u v)
      (dblCellB (val z i W) (val z i m) (val z i k) P S (val z i u) (val z i v)) := by
  have hP : ColsOK z i (fun t => p t v) (fun t => P t (val z i v)) := fun t => hp t v
  have hS : ColsOK z i (fun t => s t v) (fun t => S t (val z i v)) := fun t => hs t v
  unfold dblCell dblCellB
  refine (a.zdot_models W m (hp u) hP).chain fun _ _ hpp => ?_
  refine (a.zdot_models W m (hp u) hS).chain fun _ _ hps => ?_
  refine (a.push_models W k (hs u v)).chain fun _ _ ht => ?_
  refine (a.add_models W ((Level.ceil (.ofExpr W)).spec z (arg i)) ht hps).chain fun _ _ hsum => ?_
  exact skip_models ⟨hpp, hsum⟩

private theorem dblCell_size (W m k : Nat) (P S : Matrix) (u v b : Nat) :
    (dblCellB W m k P S u v b).size = dblCellN W m := by
  simp only [dblCellB, dblCellN, Sharing.seqB, Sharing.pureB, zdotB, zdotN,
    Sharing.sDotWordB_size, Sharing.pushB_size, Sharing.addB_size, Nat.add_zero]

def dblStep (W m k : E) (u : Grid × Grid) : Plan (Grid × Grid) :=
  let n := (cellSize (.ofExpr W) (.ofExpr m)).term
  chain (tabulate m (m*n) fun r => tabulate m n (dblCell a W m k u.1 u.2 r)) fun t =>
  skip (fun r c => (t r c).1, fun r c => (t r c).2)

theorem dblStep_models (W m k : E) {u U} (hu : PairOK z i u U) :
    Models z i (PairOK z i) (dblStep a W m k u) (dblStepB (val z i W) (val z i m) (val z i k) U) := by
  have hc : val z i (cellSize (.ofExpr W) (.ofExpr m)).term = dblCellN (val z i W) (val z i m) :=
    (cellSize (.ofExpr W) (.ofExpr m)).spec z (arg i)
  dsimp only [dblStep, dblStepB]
  rw [← hc]
  refine Models.chain (R := BuildCursor.Table z i (StateOK z i)) ?_ ?_
  · refine tabulate_models (fun r => ?_) (fun _ _ _ => rfl)
    refine tabulate_models (fun c => dblCell_models a W m k r c hu.1 hu.2) ?_
    exact fun _ _ _ => (dblCell_size ..).trans hc.symm
  · exact fun _ _ h => skip_models ⟨fun r c => (h r c).1, fun r c => (h r c).2⟩

def matrix (a : StageCursor.Alu) (l : Literals) : MatrixOps where
  init := imat a l
  step := dblStep a
  init_models B m := imat_models a l B m
  step_models := dblStep_models a

#print axioms imat_models
#print axioms dblStep_models
#print axioms matrix

end CCV.EngineCursor
