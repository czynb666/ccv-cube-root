import CCV.BuildCursor.LeafTemplate
import CCV.Sharing.TreeDefs

namespace CCV.BuildCursor.Leaf
open IndexExpr Registers Sharing Replay

variable {v z : Nat} {s : Bank v} {w c i n k b j bit : Expr v}
    {x y : Expr v → Expr v} {X Y : Bus}

private def chooseCell (c a d : Expr v) : Cell v :=
  node 2 .or (node 1 .and (pin 1 c) (pin 1 a))
    (node 1 .and (node 0 .nand (pin 0 c) (pin 0 c)) (pin 1 d))

private theorem render_chooseCell {src : Bus} {C A D : Nat} {a d : Expr v}
    (hc : c.eval z s = src C) (ha : a.eval z s = src A) (hd : d.eval z s = src D) :
    Renders z s 3 (chooseCell c a d)
      (slot src 3 (.or (.and (.var C) (.var A)) (.and (.not (.var C)) (.var D)))) :=
  render_node 2 .or (render_node 1 .and (render_pin 1 hc) (render_pin 1 ha))
    (render_node 1 .and (render_node 0 .nand (render_pin 0 hc) (render_pin 0 hc)) (render_pin 1 hd))

def chooseGate (_w c : Expr v) (x y : Expr v → Expr v) (b j : Expr v) : GateExpr v :=
  lanes 3 (fun i => chooseCell c (x i) (y i)) b j

def chooseOut (_w _c : Expr v) (_x _y : Expr v → Expr v) (b bit : Expr v) : Expr v :=
  laneOut 3 b bit

theorem eval_chooseGate (hx : ∀ e, (x e).eval z s = X (e.eval z s))
    (hy : ∀ e, (y e).eval z s = Y (e.eval z s))
    (hj : j.eval z s < (chooseB (w.eval z s) (c.eval z s) X Y (b.eval z s)).size) :
    (chooseGate w c x y b j).eval z s =
      (chooseB (w.eval z s) (c.eval z s) X Y (b.eval z s)).gate (j.eval z s) := by
  unfold chooseGate chooseB
  refine eval_lanes ?_ hj
  intro t ht
  let W := w.eval z s
  let src := arithSrc W X Y (c.eval z s)
  change t.eval z s < W at ht
  have right (r : Nat) : ¬ W+r < W := Nat.not_lt.mpr (Nat.le_add_right W r)
  have hc : c.eval z s = src (W+W) := by simp [src, arithSrc, right]
  have ha : (x t).eval z s = src (t.eval z s) := by simp [hx, src, arithSrc, ht]
  have hd : (y t).eval z s = src (W + t.eval z s) := by simp [hy, src, arithSrc, right, ht]
  exact render_chooseCell hc ha hd

theorem eval_chooseOut (_hx : ∀ e, (x e).eval z s = X (e.eval z s))
    (_hy : ∀ e, (y e).eval z s = Y (e.eval z s)) :
    (chooseOut w c x y b bit).eval z s =
      (chooseB (w.eval z s) (c.eval z s) X Y (b.eval z s)).out (bit.eval z s) := rfl

def unitGate (_w i _b j : Expr v) : GateExpr v :=
  .branch j i (.lit false) (.branch i j (.lit false) (.lit true))

def unitOut (_w _i b bit : Expr v) : Expr v := b+bit

theorem eval_unitGate (_hj : j.eval z s < (unitB (w.eval z s) (i.eval z s) (b.eval z s)).size) :
    (unitGate w i b j).eval z s =
      (unitB (w.eval z s) (i.eval z s) (b.eval z s)).gate (j.eval z s) := by
  rw [unitB, flat_gate, Words.Wire.unitAt, slot]
  change (if j.eval z s < i.eval z s then Gate.lit false else
    if i.eval z s < j.eval z s then Gate.lit false else Gate.lit true) =
      Gate.lit (decide (j.eval z s = i.eval z s))
  split
  · next h => simp [Nat.ne_of_lt h]
  · split
    · next h => simp [Nat.ne_of_gt h]
    · simp [show j.eval z s = i.eval z s by omega]

theorem eval_unitOut : (unitOut w i b bit).eval z s =
    (unitB (w.eval z s) (i.eval z s) (b.eval z s)).out (bit.eval z s) := by
  rw [unitB, flat_out]; rfl

private def clipped (n : Expr v) (x : Expr v → Expr v) (t : Expr v) : GateExpr v :=
  .branch t n (.bin .and (x t) (x t)) (.lit false)

private theorem eval_clipped (hx : ∀ e, (x e).eval z s = X (e.eval z s))
    (n t : Expr v) (a : Nat) :
    (clipped n x t).eval z s =
      slot X 0 (Words.Wire.low (n.eval z s) Words.Expr.var (t.eval z s)) a 0 := by
  simp only [clipped, GateExpr.eval, hx, Words.Wire.low]
  split <;> rfl

def lowGate (_w n : Expr v) (x : Expr v → Expr v) (_b j : Expr v) : GateExpr v := clipped n x j

def lowOut (_w _n : Expr v) (_x : Expr v → Expr v) (b bit : Expr v) : Expr v := b+bit

theorem eval_lowGate (hx : ∀ e, (x e).eval z s = X (e.eval z s))
    (_hj : j.eval z s < (lowB (w.eval z s) (n.eval z s) X (b.eval z s)).size) :
    (lowGate w n x b j).eval z s =
      (lowB (w.eval z s) (n.eval z s) X (b.eval z s)).gate (j.eval z s) := by
  rw [lowB, flat_gate]
  exact eval_clipped hx n j _

theorem eval_lowOut (_hx : ∀ e, (x e).eval z s = X (e.eval z s)) :
    (lowOut w n x b bit).eval z s =
      (lowB (w.eval z s) (n.eval z s) X (b.eval z s)).out (bit.eval z s) := by
  rw [lowB, flat_out]; rfl

def dropGate (w k : Expr v) (x : Expr v → Expr v) (_b j : Expr v) : GateExpr v :=
  clipped w x (k+j)

def dropOut (_w _k : Expr v) (_x : Expr v → Expr v) (b bit : Expr v) : Expr v := b+bit

theorem eval_dropGate (hx : ∀ e, (x e).eval z s = X (e.eval z s))
    (_hj : j.eval z s < (dropB (w.eval z s) (k.eval z s) X (b.eval z s)).size) :
    (dropGate w k x b j).eval z s =
      (dropB (w.eval z s) (k.eval z s) X (b.eval z s)).gate (j.eval z s) := by
  rw [dropB, flat_gate]
  exact eval_clipped hx w (k+j) _

theorem eval_dropOut (_hx : ∀ e, (x e).eval z s = X (e.eval z s)) :
    (dropOut w k x b bit).eval z s =
      (dropB (w.eval z s) (k.eval z s) X (b.eval z s)).out (bit.eval z s) := by
  rw [dropB, flat_out]; rfl

def zeroGate (_w _b _j : Expr v) : GateExpr v := .lit false

def zeroOut (_w b bit : Expr v) : Expr v := b+bit

theorem eval_zeroGate (_hj : j.eval z s < (zeroB (w.eval z s) (b.eval z s)).size) :
    (zeroGate w b j).eval z s = (zeroB (w.eval z s) (b.eval z s)).gate (j.eval z s) := by
  rw [zeroB, flat_gate]; rfl

theorem eval_zeroOut :
    (zeroOut w b bit).eval z s = (zeroB (w.eval z s) (b.eval z s)).out (bit.eval z s) := by
  rw [zeroB, flat_out]; rfl

def pushGate (_w k : Expr v) (x : Expr v → Expr v) (_b j : Expr v) : GateExpr v :=
  .branch j k (.lit false) (.bin .and (x (j-k)) (x (j-k)))

def pushOut (_w _k : Expr v) (_x : Expr v → Expr v) (b bit : Expr v) : Expr v := b+bit

theorem eval_pushGate (hx : ∀ e, (x e).eval z s = X (e.eval z s))
    (_hj : j.eval z s < (pushB (w.eval z s) (k.eval z s) X (b.eval z s)).size) :
    (pushGate w k x b j).eval z s =
      (pushB (w.eval z s) (k.eval z s) X (b.eval z s)).gate (j.eval z s) := by
  rw [pushB, flat_gate]
  simp only [pushGate, GateExpr.eval, hx, Words.Wire.push, ← Nat.not_lt, ite_not]
  split <;> rfl

theorem eval_pushOut (_hx : ∀ e, (x e).eval z s = X (e.eval z s)) :
    (pushOut w k x b bit).eval z s =
      (pushB (w.eval z s) (k.eval z s) X (b.eval z s)).out (bit.eval z s) := by
  rw [pushB, flat_out]; rfl

/-- Gate zero is the shared false literal. Row gates use unshifted x
    indices; the shift belongs to the output map alone. -/
def shiftedPartialGate (_w i : Expr v) (x y : Expr v → Expr v) (_b j : Expr v) : GateExpr v :=
  .branch j 1 (.lit false) (.bin .and (x (j-1)) (y i))

def shiftedPartialOut (w i : Expr v) (_x _y : Expr v → Expr v) (b bit : Expr v) : Expr v :=
  .iteLt bit (i+w) (.iteLt bit i b (b+1+(bit-i))) b

theorem eval_shiftedPartialGate (hx : ∀ e, (x e).eval z s = X (e.eval z s))
    (hy : ∀ e, (y e).eval z s = Y (e.eval z s))
    (_hj : j.eval z s < (shiftedPartialB (w.eval z s) (i.eval z s) X Y (b.eval z s)).size) :
    (shiftedPartialGate w i x y b j).eval z s =
      (shiftedPartialB (w.eval z s) (i.eval z s) X Y (b.eval z s)).gate (j.eval z s) := by
  simp only [shiftedPartialGate, GateExpr.eval, hx, hy, shiftedPartialB, seqB,
    treeLitB, patch, partialRowB, slot, padGate, ite_self]
  rfl

theorem eval_shiftedPartialOut (_hx : ∀ e, (x e).eval z s = X (e.eval z s))
    (_hy : ∀ e, (y e).eval z s = Y (e.eval z s)) :
    (shiftedPartialOut w i x y b bit).eval z s =
      (shiftedPartialB (w.eval z s) (i.eval z s) X Y (b.eval z s)).out (bit.eval z s) := by
  simp only [shiftedPartialOut, Expr.eval, shiftedPartialB, seqB, treeLitB, patch,
    partialRowB, ← Nat.not_lt, ite_not]
  rfl

#print axioms eval_chooseGate
#print axioms eval_chooseOut
#print axioms eval_unitGate
#print axioms eval_unitOut
#print axioms eval_lowGate
#print axioms eval_lowOut
#print axioms eval_dropGate
#print axioms eval_dropOut
#print axioms eval_zeroGate
#print axioms eval_zeroOut
#print axioms eval_pushGate
#print axioms eval_pushOut
#print axioms eval_shiftedPartialGate
#print axioms eval_shiftedPartialOut

end CCV.BuildCursor.Leaf
