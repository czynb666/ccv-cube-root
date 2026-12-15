import CCV.EngineCursor.Base

namespace CCV.EngineCursor
open BuildCursor StageCursor IndexExpr SeriesDag Sharing

namespace Row

private def maskedCost (W B : Form 1) := Sizes.zdot W B + Sizes.choose W

private def rowCost (W B m : Form 1) :=
  let inv := m * maskedCost W B + (Sizes.zsum W m + Sizes.sub (.ceil W) W)
  inv + (Sizes.choose W + Sizes.choose W)

private theorem masked_size (B m n j : Nat) (P : Pins) (C : Matrix) (Z : Bus) (k b : Nat) :
    (Table.maskedB B m n j P C Z k b).size = Table.maskedN (Series.width B m) B := by
  simp only [Table.maskedB, Table.maskedN, seqB, zdotB, zdotN, sDotWordB_size, chooseB_size]

private theorem row_size (B m n : Nat) (P : Pins) (C : Matrix) (Z U V : Bus) (j b : Nat) :
    (Table.rowB B m n P C Z U V j b).size = Table.rowN (Series.width B m) B m := by
  simp only [Table.rowB, Table.rowN, Table.invB, Table.invN, seqB, parB,
    zsumB, zsumN, sumTreeB_size, subB_size, chooseB_size]

variable {z i : Nat}

/-- The stride checks allocation only. Outputs are related at every index. -/
private theorem par_models (m : E) (d : Form 1) {f : E → Plan Wire} {F : Nat → Build Bus}
    (each : ∀ t, Models z i (BusOK z i) (f t) (F (val z i t)))
    (stride : ∀ t b, (F t b).size = d.val z (arg i)) :
    Models z i (ColsOK z i) (tabulate m d.term f) (parB (val z i m) (d.val z (arg i)) F) := by
  rw [← d.spec z (arg i)]
  exact tabulate_models (k := m) (n := d.term) each fun t _ b =>
    (stride t b).trans (d.spec z (arg i)).symm

private theorem choose_models (a : StageCursor.Alu) (W : E) {u U x X y Y}
    (hu : PinOK z i u U) (hx : BusOK z i x X) (hy : BusOK z i y Y) :
    Models z i (BusOK z i) (a.choose W u x y) (chooseB (val z i W) U X Y) := by
  rw [← show val z i u = U from hu]
  exact a.choose_models W u hx hy

variable (a : StageCursor.Alu) (l : Literals) (B m n : E)
  {p : Masks} {P : Pins} {s : Grid} {S : Matrix} {c : Grid} {C : Matrix}
  {zero pos neg : Wire} {Z U V : Bus}

def masked (j : E) (p : Masks) (c : Grid) (zero : Wire) (k : E) : Plan Wire :=
  let W := w B m
  chain (a.zdot W B (fun t => pickLt t n (c k (t+1)) zero) (fun t => c j (n-t)))
    fun u => a.choose W (p.inv j k) u zero

theorem masked_models (j : E) (hp : MasksOK z i p P) (hc : GridOK z i c C)
    (hz : BusOK z i zero Z) (k : E) :
    Models z i (BusOK z i) (masked a B m n j p c zero k)
      (Table.maskedB (val z i B) (val z i m) (val z i n) (val z i j) P C Z (val z i k)) := by
  dsimp only [masked, Table.maskedB]
  rw [← val_w z i B m]
  refine Models.chain (R := BusOK z i) ?_ ?_
  · refine a.zdot_models _ _ ?_ ?_
    · exact fun t => pickLt_ok t n (hc k (t+1)) hz
    · exact fun t => hc j (n-t)
  · exact fun _ _ hu => choose_models a _ (hp.inv j k) hu hz

def inv (j : E) (p : Masks) (c : Grid) (zero : Wire) : Plan Wire :=
  let W := w B m
  let d := maskedCost (.ofExpr W) (.ofExpr B)
  chain (tabulate m d.term (masked a B m n j p c zero)) fun u =>
  chain (a.zsum W m u) (a.sub (Level.ceil (.ofExpr W)).pow W zero)

theorem inv_models (j : E) (hp : MasksOK z i p P) (hc : GridOK z i c C)
    (hz : BusOK z i zero Z) :
    Models z i (BusOK z i) (inv a B m n j p c zero)
      (Table.invB (val z i B) (val z i m) (val z i n) (val z i j) P C Z) := by
  dsimp only [inv, Table.invB]
  rw [← val_w z i B m]
  refine Models.chain (R := ColsOK z i) ?_ ?_
  · refine par_models m (maskedCost (.ofExpr (w B m)) (.ofExpr B))
      (masked_models a B m n j hp hc hz) ?_
    intro t b
    rw [masked_size, ← val_w z i B m]
    rfl
  · intro u A hu
    refine (a.zsum_models (w B m) m hu).chain ?_
    intro x X hx
    exact a.sub_models (w B m) ((Level.ceil (.ofExpr (w B m))).spec z (arg i)) hz hx

def row (p : Masks) (c : Grid) (zero pos neg : Wire) (j : E) : Plan Wire :=
  let W := w B m
  chain (inv a B m n j p c zero) fun u =>
  chain (a.choose W (p.minus j) neg u) (a.choose W (p.plus j) pos)

theorem row_models (hp : MasksOK z i p P) (hc : GridOK z i c C)
    (hz : BusOK z i zero Z) (hpos : BusOK z i pos U) (hneg : BusOK z i neg V) (j : E) :
    Models z i (BusOK z i) (row a B m n p c zero pos neg j)
      (Table.rowB (val z i B) (val z i m) (val z i n) P C Z U V (val z i j)) := by
  dsimp only [row, Table.rowB]
  rw [← val_w z i B m]
  refine (inv_models a B m n j hp hc hz).chain fun _ _ hu => ?_
  refine (choose_models a (w B m) (hp.minus j) hneg hu).chain fun _ _ hv => ?_
  exact choose_models a _ (hp.plus j) hpos hv

/-- All rows share the three literals, including at order zero. -/
def rhs (p : Masks) (c : Grid) : Plan Cols :=
  let W := w B m
  let d := rowCost (.ofExpr W) (.ofExpr B) (.ofExpr m)
  chain (l.zero W) fun zero =>
  chain (l.plus W B m n) fun pos =>
  chain (l.minus W B m n) fun neg =>
  tabulate m d.term (row a B m n p c zero pos neg)

theorem rhs_models (hp : MasksOK z i p P) (hc : GridOK z i c C) :
    Models z i (ColsOK z i) (rhs a l B m n p c)
      (Table.rhsB (val z i B) (val z i m) (val z i n) P C) := by
  dsimp only [rhs, Table.rhsB]
  rw [← val_w z i B m]
  refine (l.zero_models (w B m)).chain fun _ _ hz => ?_
  refine (l.plus_models (w B m) B m n).chain fun _ _ hpos => ?_
  refine (l.minus_models (w B m) B m n).chain fun _ _ hneg => ?_
  refine par_models m (rowCost (.ofExpr (w B m)) (.ofExpr B) (.ofExpr m))
    (row_models a B m n hp hc hz hpos hneg) ?_
  intro t b
  rw [row_size, ← val_w z i B m]
  rfl

def product (W m : E) (s : Grid) (r : Cols) : Plan Cols :=
  tabulate m (Sizes.zdot (.ofExpr W) (.ofExpr m)).term fun j => a.zdot W m (s j) r

theorem product_models (W m : E) {r R} (hs : GridOK z i s S) (hr : ColsOK z i r R) :
    Models z i (ColsOK z i) (product a W m s r)
      (parB (val z i m) (zdotN (val z i W) (val z i m))
        (fun j => zdotB (val z i W) (val z i m) (S j) R)) := by
  refine par_models m (Sizes.zdot (.ofExpr W) (.ofExpr m)) ?_ ?_
  · exact fun j => a.zdot_models W m (hs j) hr
  · exact fun _ _ => sDotWordB_size ..

/-- Reuse the old columns and the shifted product wires without emitting gates. -/
def step (p : Masks) (s c : Grid) : Plan Grid :=
  let W := w B m
  let shift := (Level.ceil (.ofExpr m)).pow * B
  chain (rhs a l B m n p c) fun r =>
  chain (product a W m s r) fun y =>
  skip (fun j k => pickEq k (n+1) (shr W shift (y j)) (c j k))

theorem step_models (hp : MasksOK z i p P) (hs : GridOK z i s S) (hc : GridOK z i c C) :
    Models z i (GridOK z i) (step a l B m n p s c)
      (Table.stepB (val z i B) (val z i m) (val z i n) P S C) := by
  dsimp only [step, Table.stepB]
  rw [← val_w z i B m]
  refine (rhs_models a l B m n hp hc).chain fun _ _ hr => ?_
  refine (product_models a (w B m) m hs hr).chain fun _ _ hy => ?_
  apply skip_models
  intro j k
  have shift : val z i ((Level.ceil (.ofExpr m)).pow * B) =
      2 ^ Series.rounds (val z i m) * val z i B :=
    congrArg (· * val z i B) ((Level.ceil (.ofExpr m)).spec z (arg i))
  rw [← shift]
  exact pickEq_ok k (n+1) (shr_ok _ _ (hy j)) (hc j k)

#print axioms masked_models
#print axioms inv_models
#print axioms row_models
#print axioms rhs_models
#print axioms product_models
#print axioms step_models

end Row

def rows (a : StageCursor.Alu) (l : Literals) : RowOps where
  step := Row.step a l
  step_models := Row.step_models a l

#print axioms rows

end CCV.EngineCursor
