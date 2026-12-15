import CCV.StageCursor.Operators
import CCV.BuildCursor.Carry
import CCV.BuildCursor.LeafTemplate
import CCV.Sharing.DivDefs

namespace CCV.DivCursor
open BuildCursor StageCursor
open Sharing (Bus slots)

private def activeCell (l r : E) : Leaf.Cell 1 :=
  Leaf.node 1 .and (Leaf.pin 1 l) (Leaf.node 0 .nand (Leaf.pin 0 r) (Leaf.pin 0 r))

def active (l r : E) : Plan E :=
  straight (.lit (slots 2)) (fun b => b + .lit (slots 2 - 1)) (activeCell l r)

theorem active_models {z i : Nat} (l r : E) :
    Models z i (PinOK z i) (active l r) (Sharing.activeB (val z i l) (val z i r)) := by
  let src : Bus := fun j => if j = 0 then val z i l else val z i r
  have hl : val z i l = src 0 := rfl
  have hr : val z i r = src 1 := rfl
  have cell : Leaf.Renders z (IndexExpr.arg i) 2 (activeCell l r)
      (Sharing.slot src 2 (.and (.var 0) (.not (.var 1)))) :=
    Leaf.render_node 1 .and (Leaf.render_pin 1 hl)
      (Leaf.render_node 0 .nand (Leaf.render_pin 0 hr) (Leaf.render_pin 0 hr))
  exact straight_models (fun _ => rfl) (fun _ => rfl) cell

/-- The comparator roots form a bus with a bound bit index. Its address
    formula agrees with `parB.out` even outside the allocated rows. -/
private def leadTests (a : Alu) (h t w : E) (u : Cols) (y : Wire) : Plan Wire := fun b =>
  let n := Carry.cells .test h
  let rows := tabulate w n (fun j => a.ule h t (u j) y) b
  ⟨rows.size, b.wk + .var 0 * n.wk + (n.wk - 1), rows.emit⟩

private theorem leadTests_models (a : Alu) {z i H : Nat} {h : E} (t w : E) {u U y Y}
    (hh : val z i h = 2^H) (hu : ColsOK z i u U) (hy : BusOK z i y Y) :
    Models z i (BusOK z i) (leadTests a h t w u y)
      (Sharing.parB (val z i w) (Sharing.uleN H (val z i t))
        (fun j => Sharing.uleB H (val z i t) (U j) Y)) := by
  let n := Carry.cells .test h
  have hn : val z i n = Sharing.uleN H (val z i t) := Carry.eval_cells .test hh
  rw [← hn]
  have rows := tabulate_models (k := w) (n := n) (a := fun j => a.ule h t (u j) y)
    (p := fun j => Sharing.uleB H (val z i t) (U j) Y)
    (fun j => a.ule_models t hh (hu j) hy) (fun _ _ _ => hn.symm)
  intro b
  refine ⟨(rows b).size, ?_, (rows b).gate⟩
  intro j
  change wireVal z i b.wk j + j * wireVal z i n.wk j + (wireVal z i n.wk j - 1) =
    val z i b + j * val z i n + (Sharing.uleN H (val z i t) - 1)
  rw [wk, wk, hn]

def lead (a : Alu) (h t w : E) (y : Wire) : Plan (Cols × Wire × E) :=
  chain (tabulate w t (a.unit t)) fun u =>
  chain (leadTests a h t w u y) fun tests =>
  chain (a.zero 1) fun zeros =>
  let pin := read zeros 0
  skip (u, .iteLt (.var 0) w.wk tests pin.wk, pin)

theorem lead_models (a : Alu) {z i H : Nat} {h : E} (t w : E) {y Y}
    (hh : val z i h = 2^H) (hy : BusOK z i y Y) :
    Models z i (Both (ColsOK z i) (Both (BusOK z i) (PinOK z i))) (lead a h t w y)
      (Sharing.divLeadB H (val z i t) (val z i w) Y) := by
  unfold lead Sharing.divLeadB
  rw [Sharing.unitN_eq]
  have units : Models z i (ColsOK z i) (tabulate w t (a.unit t))
      (Sharing.parB (val z i w) (val z i t) (Sharing.unitB (val z i t))) :=
    tabulate_models (fun j => a.unit_models t j) (fun _ _ _ => Sharing.unitN_eq _)
  refine units.chain fun u U hu => ?_
  refine (leadTests_models a t w hh hu hy).chain fun tests Tests ht => ?_
  refine (a.zero_models (z := z) (i := i) 1).chain fun zeros Z hz => ?_
  have hp : val z i (read zeros 0) = Z 0 := hz.read 0
  refine skip_models ⟨hu, ?_, hp⟩
  intro j
  change (if j < wireVal z i w.wk j then wireVal z i tests j else
    wireVal z i (read zeros 0).wk j) = (if j < val z i w then Tests j else Z 0)
  rw [wk, ht j, wk, hp]

#print axioms active_models
#print axioms lead_models

end CCV.DivCursor
