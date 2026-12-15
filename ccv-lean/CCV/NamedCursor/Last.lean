import CCV.IndexExpr.Shape
import CCV.MuxCursor.Code
import CCV.MuxCursor.Frame
import CCV.NamedGraph.Readout

namespace CCV.NamedCursor.Last
open Registers Replay Sharing IndexExpr TreeCursor
open CCV.IndexExpr.Shape (dim)
open CCV.MuxCursor.Plan (closed)
open CCV.NamedGraph (lastDag pick)

theorem size (q : Nat) : (lastDag q).size = q+q + slots (q.log2+2) := by
  rw [lastDag, Encoding.Circuit.dag_size, List.length_singleton, Nat.one_mul]

theorem input_gate {q i : Nat} (hi : i < q+q) : (lastDag q).gate i = .inp i :=
  extend_gate_old (inputsDag (q+q)) (Encoding.Circuit.build (q+q) (q.log2+2) [pick q] (q+q)) hi

/-- Safety of the compiled singleton block makes the descriptor exact, including padding. -/
theorem slot_gate (q : Nat) {j : Nat} (hj : j < slots (q.log2+2)) :
    (lastDag q).gate (q+q+j) =
      slot id (q.log2+2) (Encoding.Circuit.clip (q+q) (pick q)) (q+q) j := by
  have hd (e : Words.Expr) (he : e ∈ [pick q]) : e.depth ≤ q.log2+2 := by
    rw [List.mem_singleton.mp he, pick]
    exact Nat.le_trans (Encoding.depth_anyTree (d := 1) (fun _ _ => Nat.le_refl _)) (by omega)
  let p := Encoding.Circuit.build (q+q) (q.log2+2) [pick q] (q+q)
  have hs : Safe (q+q) p := (Encoding.Circuit.build_spec hd (q+q) []).1
  have hp : j < p.size := by
    change j < 1 * slots (q.log2+2)
    rwa [Nat.one_mul]
  refine ((extend_exact_iff (inputsDag (q+q)) p).mpr hs j hp).trans ?_
  change slot id (q.log2+2) (Encoding.Circuit.bus (q+q) [pick q] (j / slots (q.log2+2)))
    (q+q + j / slots (q.log2+2) * slots (q.log2+2)) (j % slots (q.log2+2)) = _
  rw [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.zero_mul, Nat.add_zero]
  rfl

def cells {v : Nat} (q : Expr v) : Expr v := q.top * 8 - 1

theorem eval_cells {v : Nat} (q : Expr v) (z : Nat) (x : Bank v) :
    (cells q).eval z x = slots ((q.eval z x).log2+2) := by
  rw [slots, Nat.add_assoc _ 2 1, Nat.pow_add]
  rfl

private theorem eval_dim {v : Nat} (q : Expr 0) (z : Nat) (x : Bank v) :
    (closed q).eval z x = dim q z := MuxCursor.Plan.eval_closed ..

private def wire (pin : Expr 6) : Twig.Code 6 := Twig.leaf (.bin .and pin pin)

private theorem wire_tracks (pin : Expr 6) (z : Nat) (x : Bank 6) :
    Twig.Tracks z x id (.var (pin.eval z x)) (wire pin) := Twig.Tracks.leaf rfl

/-- The input prefix is followed by one padded OR tree. Its leaf at offset `j`
    is the AND of the two input copies at `j` and `q+j`. -/
def patch (q : Expr 0) : Patch where
  conj := false
  len := closed q
  cells := cells (closed q)
  base := closed q + closed q
  pos := Expr.idNo - (closed q + closed q)
  bypass := .iteLt .idNo (closed q + closed q) 1 0
  direct := .inp (.var 0)
  leaf := Twig.fork .and (wire (.var 2)) (wire (closed q + .var 2)) (.var 3) (.var 4) (.var 5)

def program (q : Expr 0) (r : Nat) : MuxCursor.Code := MuxCursor.Code.ofPatch (patch q) r

theorem leaves (q : Expr 0) (z i : Nat) :
    (patch q).Leaves z i id (dim q z + dim q z)
      (fun j => .and (.var j) (.var (dim q z+j))) := by
  intro off ho h b j _
  change off < (closed q).eval z (arg i) at ho
  rw [eval_dim] at ho
  let x := Patch.frame i 1 off (slots h) b j
  have hr := wire_tracks (closed q + .var 2) z x
  have he : (closed q + Expr.var 2).eval z x = dim q z + off :=
    congrArg (· + off) (eval_dim q z x)
  rw [he] at hr
  simp only [Encoding.Circuit.clip, ite_eq_left (show off < dim q z + dim q z by omega),
    ite_eq_left (Nat.add_lt_add_left ho (dim q z))]
  exact Twig.Tracks.fork (e := .and (.var off) (.var (dim q z + off))) (op := .and) rfl
    (wire_tracks (.var 2) z x) hr (.var 3) (.var 4) (.var 5) (h := h) rfl

theorem patch_matches {q : Expr 0} {z i : Nat} (hi : i < (lastDag (dim q z)).size) :
    (patch q).Matches z i ((lastDag (dim q z)).gate i) := by
  have eb : (patch q).base.eval z (arg i) = dim q z + dim q z :=
    congrArg (fun u => u+u) (eval_dim q z (arg i))
  have et : (patch q).bypass.eval z (arg i) = (if i < dim q z + dim q z then 1 else 0) := by
    rw [← eb]; rfl
  by_cases hp : i < dim q z + dim q z
  · rw [input_gate hp]
    exact .direct (by rw [et, ite_eq_left hp]; decide) rfl
  rw [size] at hi
  have hj : i - (dim q z + dim q z) < slots ((dim q z).log2+2) := by omega
  have ec : (patch q).cells.eval z (arg i) = slots ((dim q z).log2+2) := by
    rw [patch, eval_cells, eval_dim]
  have ep : (patch q).pos.eval z (arg i) = i - (dim q z + dim q z) := congrArg (i - ·) eb
  refine .tree (by rw [et, ite_eq_right hp]) ec (by rwa [ep]) (leaves q z i) ?_
  have eg := slot_gate (dim q z) hj
  rw [Nat.add_sub_of_le (Nat.le_of_not_lt hp)] at eg
  rw [eb, ep, show (patch q).len.eval z (arg i) = dim q z from eval_dim ..]
  exact eg.symm

theorem spec {q : Expr 0} {r z i : Nat} (hi : i < (lastDag (dim q z)).size)
    (hr : i < (z+2)^r) : (program q r).Spec z i ((lastDag (dim q z)).gate i) :=
  MuxCursor.Code.patch_spec (patch_matches hi) hr

theorem radius_le (q : Expr 0) (r : Nat) : r ≤ (program q r).radius := Nat.le_max_left ..

/-- Standalone bound when the caller does not supply a surrounding graph's exponent. -/
def power (q : Expr 0) := (q + q + cells q).degree 0

theorem size_lt (q : Expr 0) (z : Nat) : (lastDag (dim q z)).size < (z+2)^power q := by
  rw [size, dim, ← eval_cells]
  exact ((q + q + cells q).small_of_bound 0 z (fun _ => 0) (fun j => j.elim0) (Nat.le_refl _)).lt

theorem uniform (q : Expr 0) :
    let a := program q (power q)
    LogUniform a.gen (fun z => lastDag (dim q z)) a.exponent a.budget := by
  intro a
  apply a.uniform (power q) (radius_le ..)
  · exact fun z => Nat.le_of_lt (size_lt q z)
  · intro z
    have h := size_lt q z
    rw [size] at h
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_lt h)
  · exact fun z i hi => spec hi (Nat.lt_trans hi (size_lt q z))

#print axioms slot_gate
#print axioms leaves
#print axioms patch_matches
#print axioms spec
#print axioms size_lt
#print axioms uniform

end CCV.NamedCursor.Last
