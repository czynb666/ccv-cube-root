import CCV.StageCursor.Operators
import CCV.BuildCursor.LeafTemplate

namespace CCV.MantCursor
open BuildCursor StageCursor IndexExpr

/-- Both shifted operands alias the quotient. The high test takes priority. -/
def updateMant (a : Alu) (B : E) (q : Wire) : Plan Wire :=
  chain (a.choose B (read q B) (rewire q (1 + .var 0)) q) fun lo =>
  a.choose B (read q (B+1)) (rewire q (2 + .var 0)) lo

theorem updateMant_models (a : Alu) {z i : Nat} (B : E) {q Q} (hq : BusOK z i q Q) :
    Models z i (BusOK z i) (updateMant a B q) (Mantissa.updateMantB (val z i B) Q) := by
  have shift (n : Nat) : BusOK z i (rewire q (.lit n + .var 0)) (fun t => Q (n+t)) :=
    hq.rewire (Y := fun t => n+t) (fun _ => rfl)
  have first := a.choose_models B (read q B) (shift 1) hq
  rw [hq.read] at first
  unfold updateMant Mantissa.updateMantB
  refine first.chain fun _ _ hlo => ?_
  have second := a.choose_models B (read q (B+1)) (shift 2) hlo
  rw [hq.read] at second
  exact second

/-- Render the padded `l AND NOT h` patch, including both copies of `h`. -/
private def active (l h : E) : Plan E :=
  straight (.lit (Sharing.slots 2)) (fun b => b + .lit (Sharing.slots 2 - 1))
    (Leaf.node 1 .and (Leaf.pin 1 l) (Leaf.node 0 .nand (Leaf.pin 0 h) (Leaf.pin 0 h)))

private theorem active_models {z i : Nat} (l h : E) :
    Models z i (PinOK z i) (active l h) (Sharing.activeB (val z i l) (val z i h)) := by
  unfold active
  refine straight_models (fun _ => rfl) (fun _ => rfl) ?_
  let src : Sharing.Bus := fun t => if t = 0 then val z i l else val z i h
  have hl : val z i l = src 0 := rfl
  have hh : val z i h = src 1 := rfl
  exact Leaf.render_node 1 .and (Leaf.render_pin 1 hl)
    (Leaf.render_node 0 .nand (Leaf.render_pin 0 hh) (Leaf.render_pin 0 hh))

private def pad (w r : E) (x : Wire) : Wire := concat w x r.wk

private theorem pad_ok {z i : Nat} (w r : E) {x X} (hx : BusOK z i x X) :
    BusOK z i (pad w r x) (Mantissa.updatePad (val z i w) (val z i r) X) :=
  hx.concat (Y := fun _ => val z i r) (fun t => wk z i t r) w

private def delta (lo hi : E) : Wire := .iteLt (.var 0) 1 lo.wk hi.wk

private theorem delta_ok {z i : Nat} {lo L hi H} (hl : PinOK z i lo L) (hh : PinOK z i hi H) :
    BusOK z i (delta lo hi) (fun t => if t = 0 then L else H) := by
  intro t
  change (if t < 1 then wireVal z i lo.wk t else wireVal z i hi.wk t) = _
  unfold PinOK at hl hh
  simp only [Nat.lt_one_iff, wk, hl, hh]

private def kBits (j : E) : E := (2*j).log + 1

def updateExp (a : Alu) (B j r : E) (q k : Wire) : Plan Wire :=
  let L := kBits (j+1)
  let hi := read q (B+1)
  chain (active (read q B) hi) fun lo =>
  a.add (Level.bits (.ofExpr L)).pow L (pad (kBits j) r k) (pad 2 r (delta lo hi))

theorem updateExp_models (a : Alu) {z i : Nat} (B j r : E) {q Q k K}
    (hq : BusOK z i q Q) (hk : BusOK z i k K) :
    Models z i (BusOK z i) (updateExp a B j r q k)
      (Mantissa.updateExpB (val z i B) (val z i j) (val z i r) Q K) := by
  let L := kBits (j+1)
  have hp : val z i (Level.bits (.ofExpr L)).pow = 2 ^ Words.Bits.rounds (val z i L) :=
    (Level.bits (.ofExpr L)).spec z (arg i)
  have act := active_models (z := z) (i := i) (read q B) (read q (B+1))
  rw [hq.read, hq.read] at act
  dsimp only [updateExp, Mantissa.updateExpB]
  refine act.chain fun _ _ hlo => ?_
  exact a.add_models L hp (pad_ok (kBits j) r hk) (pad_ok 2 r (delta_ok hlo (hq.read (B+1))))

#print axioms active_models
#print axioms updateMant_models
#print axioms updateExp_models

end CCV.MantCursor
