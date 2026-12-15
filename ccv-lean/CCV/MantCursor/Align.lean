import CCV.StageCursor.Operators
import CCV.BuildCursor.LeafTemplate
import CCV.TreeCursor.TwigBit

namespace CCV.MantCursor
open BuildCursor StageCursor IndexExpr
open BuildCursor.Leaf
open Sharing (Bus arithSrc slot barrelAt barrelStepB barrelB chooseN)

variable {z i : Nat} {x y : Wire} {X Y : Bus}

/-- The bounded count never needs to represent an untruncated dynamic power. -/
private def amount (w t : E) : E :=
  .iteLt w 1 0 (TreeCursor.Twig.place (w-1) t)

private theorem amount_val (w t : E) :
    val z i (amount w t) = Sharing.shiftAmount (val z i w) (val z i t) := by
  change (if val z i w < 1 then 0 else (TreeCursor.Twig.place (w-1) t).eval z (arg i)) = _
  rw [TreeCursor.Twig.eval_place, Sharing.shiftAmount_eq]
  change (if val z i w < 1 then 0 else min (val z i w - 1 + 1) (2^val z i t)) = _
  split
  next h => rw [show val z i w = 0 by omega, Nat.min_eq_left (Nat.zero_le _)]
  next h => rw [Nat.sub_add_cancel (Nat.le_of_not_lt h)]

private def shiftedPin (x : Wire) (d u : E) : Cell 1 := fun b q =>
  .branch u d (.lit false) (pin 1 (read x (u-d)) b q)

private theorem render_shiftedPin {src : Bus} {d u : E}
    (h : val z i (read x (u-d)) = src (val z i u - val z i d)) :
    Renders z (arg i) 1 (shiftedPin x d u)
      (slot src 1 (Words.Wire.push (val z i d) Words.Expr.var (val z i u))) := by
  intro b q hq
  rw [Words.Wire.push, shiftedPin, GateExpr.eval]
  by_cases he : val z i d ≤ val z i u
  · rw [ite_eq_left he, ite_eq_right (Nat.not_lt.mpr he)]
    exact render_pin 1 h b q hq
  · rw [ite_eq_right he, ite_eq_left (Nat.lt_of_not_ge he)]
    simp only [GateExpr.eval, slot, Sharing.padGate, ite_self]

private def shiftCell (x : Wire) (c d u : E) : Cell 1 :=
  node 2 .or (node 1 .and (pin 1 c) (shiftedPin x d u))
    (node 1 .and (node 0 .nand (pin 0 c) (pin 0 c)) (pin 1 (read x u)))

private def rowOut (b : E) : Wire := laneOut 3 b.wk (.var 0)

private theorem rowOut_ok (b : E) :
    BusOK z i (rowOut b) (fun u => Sharing.root (val z i b + u * Sharing.slots 3) 3) := by
  intro u
  change wireVal z i b.wk u + u * Sharing.slots 3 + (Sharing.slots 3 - 1) = _
  rw [wk]
  rfl

def barrelRow (w t : E) (x : Wire) (c : E) : Plan Wire :=
  straight (w * 15) rowOut (lanes 3 (shiftCell x c (amount w t)))

theorem barrelRow_models (w t : E) (hx : BusOK z i x X) (c : E) :
    Models z i (BusOK z i) (barrelRow w t x c)
      (barrelStepB .left (val z i w) (val z i t) X (val z i c)) := by
  refine straight_models (fun _ => rfl) (fun b => rowOut_ok b) ?_
  intro b j hj
  unfold barrelStepB
  refine eval_lanes ?_ hj
  intro u hu
  let W := val z i w
  let src := arithSrc W X X (val z i c)
  change val z i u < W at hu
  have hc : val z i c = src (W+W) := by
    simp [src, arithSrc, Nat.not_lt.mpr (Nat.le_add_right W W)]
  have hr : val z i (read x u) = src (val z i u) := by
    rw [hx.read]; exact (ite_eq_left hu).symm
  let d := amount w t
  have hl : val z i (read x (u-d)) = src (val z i u - val z i d) := by
    rw [hx.read]; exact (ite_eq_left (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hu)).symm
  rw [Sharing.shiftOp, ← amount_val w t]
  exact render_node 2 .or (render_node 1 .and (render_pin 1 hc) (render_shiftedPin hl))
    (render_node 1 .and (render_node 0 .nand (render_pin 0 hc) (render_pin 0 hc)) (render_pin 1 hr))

/-- Row zero reads the incoming bus; every later row reads the previous roots. -/
def barrelOut (w b : E) (x : Wire) (t : E) : Wire :=
  .iteLt t.wk 1 x (rowOut (b + (t-1)*(w*15)))

theorem barrelOut_ok (w b t : E) (hx : BusOK z i x X) :
    BusOK z i (barrelOut w b x t) (barrelAt (val z i w) (val z i b) X (val z i t)) := by
  intro u
  change (if wireVal z i t.wk u < 1 then wireVal z i x u else
    wireVal z i (rowOut (b + (t-1)*(w*15))) u) = _
  rw [wk, hx u, rowOut_ok _ u]
  change (if val z i t < 1 then X u else Sharing.root
    (val z i b + (val z i t - 1)*chooseN (val z i w) + u*Sharing.slots 3) 3) = _
  cases val z i t with
  | zero => rfl
  | succ t => rw [ite_eq_right (Nat.not_lt.mpr (Nat.succ_pos t))]; rfl

private def barrelRows (w b : E) (x y : Wire) (k : E) : Plan Cols :=
  tabulate k (w*15) fun t => barrelRow w t (barrelOut w b x t) (read y t)

def barrelLeft (w : E) (x y : Wire) (k : E) : Plan Wire := fun b =>
  let rows := barrelRows w b x y k b
  ⟨rows.size, barrelOut w b x k, rows.emit⟩

theorem barrelLeft_models (w k : E) (hx : BusOK z i x X) (hy : BusOK z i y Y) :
    Models z i (BusOK z i) (barrelLeft w x y k)
      (barrelB .left (val z i w) X Y (val z i k)) := by
  intro b
  let W := val z i w
  have rows : Models z i (ColsOK z i) (barrelRows w b x y k)
      (Sharing.parB (val z i k) (chooseN W) fun t =>
        barrelStepB .left W t (barrelAt W (val z i b) X t) (Y t)) := by
    refine tabulate_models (n := w*15) (fun t => ?_) (fun _ _ _ => rfl)
    rw [← hy.read t]
    exact barrelRow_models w t (barrelOut_ok w b t hx) _
  exact ⟨(rows b).size, barrelOut_ok w b k hx, (rows b).gate⟩

def align (a : Alu) (B j : E) (ak an : Wire) : Plan Wire :=
  let w := B + 2*j
  chain (a.low w B an) fun p => barrelLeft w p ak ((2*j).log + 1)

theorem align_models (a : Alu) (B j : E) {ak K an N}
    (hk : BusOK z i ak K) (hn : BusOK z i an N) :
    Models z i (BusOK z i) (align a B j ak an) (Mantissa.alignB (val z i B) (val z i j) K N) := by
  dsimp only [align, Mantissa.alignB]
  refine (a.low_models (B + 2*j) B hn).chain fun _ _ hp => ?_
  exact barrelLeft_models (B + 2*j) ((2*j).log + 1) hp hk

def shiftBank (a : Alu) (m B j : E) (s : State) : Plan Cols :=
  tabulate m (Sizes.align (.ofExpr B) (.ofExpr j)).term fun u =>
    align a B j (s u).2 (s u).1

theorem shiftBank_models (a : Alu) {z i : Nat} (m B j : E) {s S} (hs : StateOK z i s S) :
    Models z i (ColsOK z i) (shiftBank a m B j s)
      (Mantissa.shiftBankB (val z i m) (val z i B) (val z i j) S) := by
  let cost := Sizes.align (.ofExpr B) (.ofExpr j)
  have hn : val z i cost.term = Mantissa.alignN (val z i B) (val z i j) := cost.spec z (arg i)
  dsimp only [shiftBank, Mantissa.shiftBankB]
  rw [← hn]
  refine tabulate_models (fun u => align_models a B j (hs u).2 (hs u).1) ?_
  intro u _ b
  rw [Mantissa.alignB_size, hn]

#print axioms barrelRow_models
#print axioms barrelOut_ok
#print axioms barrelLeft_models
#print axioms align_models
#print axioms shiftBank_models

end CCV.MantCursor
