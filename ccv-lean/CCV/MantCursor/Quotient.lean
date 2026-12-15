import CCV.StageCursor.Operators

namespace CCV.MantCursor
open BuildCursor StageCursor IndexExpr

variable {z i : Nat}

/-- One physical gate supplies the zero address for the entire update. -/
def zeroPin : Plan E := straight 1 id (fun _ _ => .lit false)

theorem zeroPin_models : Models z i (PinOK z i) zeroPin (Sharing.treeLitB false) := by
  unfold zeroPin
  refine straight_models (fun _ => rfl) (fun _ => rfl) ?_
  intro b j _
  change Replay.Gate.lit false = Sharing.padGate 0 (.lit false) (val z i j)
  simp [Sharing.padGate]

private theorem pad_ok (w r : E) {x X} (hx : BusOK z i x X) :
    BusOK z i (concat w x r.wk) (Mantissa.updatePad (val z i w) (val z i r) X) :=
  hx.concat (Y := fun _ => val z i r) (fun t => wk z i t r) w

private theorem double_ok (r : E) {x X} (hx : BusOK z i x X) :
    BusOK z i (concat 1 r.wk x) (fun t => if 1 ≤ t then X (t-1) else val z i r) := by
  have hr : BusOK z i r.wk (fun _ => val z i r) := fun t => wk z i t r
  intro t
  rw [hr.concat hx 1 t]
  change (if t < 1 then val z i r else X (t-1)) = _
  cases t <;> simp

/-- Both padding and doubling are aliases. Only the multiplier and divider
    allocate gates in the quotient segment. -/
def updateQuot (a : Alu) (d : Divider) (B W r : E) (n x y : Wire) : Plan Wire :=
  let w := Form.greatest (.ofExpr B) (.ofExpr W)
  chain (a.times (Level.bits (2*w)).pow w.term (concat B n r.wk) (concat W x r.wk)) fun p =>
  d.divide (B+W+1) (concat 1 r.wk p) (concat W y r.wk)

theorem updateQuot_models (a : Alu) (d : Divider) (B W r : E) {n N x X y Y}
    (hn : BusOK z i n N) (hx : BusOK z i x X) (hy : BusOK z i y Y) :
    Models z i (BusOK z i) (updateQuot a d B W r n x y)
      (Mantissa.updateQuotB (val z i B) (val z i W) (val z i r) N X Y) := by
  let w := Form.greatest (.ofExpr B) (.ofExpr W)
  have hw : val z i w.term = max (val z i B) (val z i W) := w.spec z (arg i)
  have ht := a.times_models (H := Words.Bits.rounds (2 * max (val z i B) (val z i W)))
    (h := (Level.bits (2*w)).pow) w.term ((Level.bits (2*w)).spec z (arg i))
    (pad_ok B r hn) (pad_ok W r hx)
  rw [hw] at ht
  unfold updateQuot Mantissa.updateQuotB
  refine ht.chain ?_
  intro p P hp
  exact d.models (B+W+1) (double_ok r hp) (pad_ok W r hy)

#print axioms zeroPin_models
#print axioms updateQuot_models

end CCV.MantCursor
