import CCV.DraftCursor.Band
import CCV.DraftCursor.Driven

namespace CCV.DraftCursor
open Replay Sharing TreeCursor IndexExpr Registers
open IndexExpr.Shape (dim)
open MuxCursor.Plan (closed)

theorem closed_eq {v : Nat} (e : Expr 0) (z : Nat) (x : Bank v) :
    (closed e).eval z x = dim e z := MuxCursor.Plan.eval_closed ..

structure Layout where
  conj : Bool
  inputs : Expr 0
  count : Expr 0
  len : Expr 0
  entry : Expr 6 → Expr 6 → Expr 6

namespace Layout

structure Encodes (P : Layout) (z : Nat) (B : Band) : Prop where
  conj : P.conj = B.conj
  inputs : dim P.inputs z = B.inputs
  count : dim P.count z = B.count
  len : dim P.len z = B.len
  entry : ∀ p k (s : Bank 6), (P.entry p k).eval z s = B.entry (p.eval z s) (k.eval z s)

variable (P : Layout)

def cells := NamedCursor.Last.cells P.len
def span := P.inputs + P.count * P.cells
def tap (j : Expr 1) := closed P.inputs + j * closed P.cells + (closed P.cells - 1)
def row (i : Expr 6) := (i - closed P.inputs) / closed P.cells

def patch : Patch where
  conj := P.conj
  len := closed P.len
  cells := closed P.cells
  base := closed P.inputs + ((Expr.idNo - closed P.inputs) / closed P.cells) * closed P.cells
  pos := (Expr.idNo - closed P.inputs) % closed P.cells
  bypass := .iteLt .idNo (closed P.inputs) 1 0
  direct := .inp (.var 0)
  leaf := literalCode (closed P.inputs) (P.entry (P.row (.var 0)) (.var 2)) (.var 3) (.var 4) (.var 5)

namespace Encodes
variable {P : Layout} {z : Nat} {B : Band} (h : P.Encodes z B)
include h

theorem cells : dim P.cells z = B.cells := by
  change (NamedCursor.Last.cells P.len).eval z (fun _ => 0) = _
  rw [NamedCursor.Last.eval_cells, show P.len.eval z (fun _ => 0) = B.len from h.len]; rfl

theorem span : dim P.span z = B.net.size := by
  change dim P.inputs z + dim P.count z * dim P.cells z = _
  rw [h.inputs, h.count, h.cells, B.size]

theorem tap (j : Expr 1) (i : Nat) : (P.tap j).eval z (arg i) = B.pin (j.eval z (arg i)) := by
  let s := arg i
  change (closed P.inputs).eval z s + j.eval z s * (closed P.cells).eval z s +
    ((closed P.cells).eval z s - 1) = _
  rw [closed_eq, closed_eq, h.inputs, h.cells]; rfl

theorem leaves (i : Nat) : P.patch.Leaves z i id B.inputs (B.term ((i-B.inputs)/B.cells)) := by
  intro k _ d b j _
  let x : Bank 6 := Patch.frame i 1 k (slots d) b j
  let p := P.row (.var 0)
  have hp : p.eval z x = (i-B.inputs)/B.cells := by
    change (i-(closed P.inputs).eval z x)/(closed P.cells).eval z x = _
    rw [closed_eq, closed_eq, h.inputs, h.cells]
  have hl := literal_tracks (z := z) (x := x) (closed P.inputs) (P.entry p (.var 2))
  rw [h.entry, hp, closed_eq, h.inputs] at hl
  exact hl (.var 3) (.var 4) (.var 5) (h := d) rfl

theorem matches_gate {i : Nat} (hi : i < B.net.size) : P.patch.Matches z i (B.net.gate i) := by
  let s := arg i
  have on : P.patch.bypass.eval z s = (if i < B.inputs then 1 else 0) := by
    change (if i < (closed P.inputs).eval z s then 1 else 0) = _
    rw [closed_eq, h.inputs]
  by_cases pre : i < B.inputs
  · rw [B.input_gate pre]
    exact .direct (by rw [on, ite_eq_left pre]; decide) rfl
  have hc : P.patch.cells.eval z s = B.cells := (closed_eq P.cells z s).trans h.cells
  have hn : P.patch.len.eval z s = B.len := (closed_eq P.len z s).trans h.len
  let p := (i-B.inputs)/B.cells
  let j := (i-B.inputs)%B.cells
  have hp : p < B.count := by
    rw [B.size] at hi
    exact (Nat.div_lt_iff_lt_mul (show 0 < B.cells from slots_pos _)).mpr (by omega)
  have hj : j < B.cells := Nat.mod_lt _ (slots_pos _)
  have ep : P.patch.pos.eval z s = j := by
    change (i-(closed P.inputs).eval z s)%(closed P.cells).eval z s = _
    rw [closed_eq, closed_eq, h.inputs, h.cells]
  have eb : P.patch.base.eval z s = B.inputs + p * B.cells := by
    change (closed P.inputs).eval z s + (i-(closed P.inputs).eval z s)/(closed P.cells).eval z s *
      (closed P.cells).eval z s = _
    rw [closed_eq, closed_eq, h.inputs, h.cells]
  refine .tree (h := B.height) (by rw [on, ite_eq_right pre]) hc (by rw [ep]; exact hj)
    (h.leaves i) ?_
  have e := B.slot_gate hp hj
  have addr : B.inputs + p*B.cells+j = i := by
    unfold p j
    rw [Nat.add_assoc, Nat.mul_comm, Nat.div_add_mod, Nat.add_sub_of_le (Nat.le_of_not_lt pre)]
  dsimp only at e
  rw [addr] at e
  rw [ep, eb, hn, show P.patch.conj = B.conj from h.conj]
  exact e.symm

end Encodes

theorem driven {B : Nat → Band} (h : ∀ z, P.Encodes z (B z)) :
    Driven (fun z => (B z).net) P.span := by
  refine ⟨fun z => (h z).span, MuxCursor.Code.ofPatch P.patch (P.span.degree 0), ?_⟩
  intro z i hi
  apply MuxCursor.Code.patch_spec ((h z).matches_gate hi)
  exact Nat.lt_trans hi (by rw [← (h z).span]; exact dim_lt _ _)

#print axioms Encodes.matches_gate
#print axioms driven

end Layout
end CCV.DraftCursor
