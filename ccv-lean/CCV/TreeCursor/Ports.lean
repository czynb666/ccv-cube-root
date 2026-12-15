import CCV.TreeCursor.Square
import CCV.TreeCursor.Select

namespace CCV.TreeCursor.Shape
open Registers Replay Sharing IndexExpr Patch

variable (s : Shape)

def port : Patch where
  conj := false
  len := 11 * s.n.wk
  cells := s.cells
  base := s.base
  pos := s.pos
  leaf := Twig.port (lift s.w.wk) (lift s.n.wk) (lift s.m.wk) (lift s.layer)
    (lift (s.row - 11*s.n.wk)) (lift s.col) (.var 2) (.var 3) (.var 4) (.var 5)

def route := Patch.select s.layer s.last s.square s.port

def optionTerm (z t u r : Nat) : Words.Expr :=
  let prev := RowLayout.prev (s.W z) (s.N z) (s.M z) (t-1)
  let pitch := RowLayout.pitch (s.N z)
  .and (prev (u / pitch - 11*s.N z) r) (.lit (RowLayout.optionBit (u % pitch) (some r)))

theorem eval_port_len (z i : Nat) : s.port.len.eval z (arg i) = 11 * s.N z :=
  congrArg (11 * ·) (eval_closed s.n z (arg i))

theorem eval_port_row (z i : Nat) : (s.row - 11*s.n.wk).eval z (arg i) =
    s.row.eval z (arg i) - 11*s.N z := by
  change s.row.eval z (arg i) - 11*s.n.wk.eval z (arg i) = _
  rw [eval_closed]
  rfl

variable {s} {z i t u j : Nat} {g : Gate}

theorem At.port_leaves (a : s.At z i t u j) :
    s.port.Leaves z i ((s.table z).wire (s.table z).inputs id) ((s.table z).count t)
      (s.optionTerm z t u) := by
  intro r _ h b k _
  have e := Twig.eval_port (lift s.w.wk) (lift s.n.wk) (lift s.m.wk) (lift s.layer)
    (lift (s.row - 11*s.n.wk)) (lift s.col) (.var 2) (.var 3) (.var 4) (.var 5) z
    (frame i 1 r (slots h) b k) (h := h) rfl (Sheet.body (s.W z) (s.N z) (s.M z))
  dsimp only at e
  simp only [eval_lift_frame, eval_port_row, eval_closed, a.fields.1, a.coords.1, a.coords.2] at e
  exact e

def portSlot (s : Shape) (z t u j : Nat) : Gate :=
  let a := s.table z
  let pitch := RowLayout.pitch (s.N z)
  let prev := RowLayout.prev (s.W z) (s.N z) (s.M z) (t-1)
  slot (a.wire a.inputs id) a.height (Encoding.Circuit.clip (a.count t)
    (RowLayout.portExpr (s.N z) prev (u / pitch - 11*s.N z) (u % pitch))) (a.base t u) j

theorem At.port_matches (a : s.At z i t u j) : s.port.Matches z i (s.portSlot z t u j) := by
  have hj : s.port.pos.eval z (arg i) < slots (s.table z).height := by
    change s.pos.eval z (arg i) < _
    rw [a.fields.2.2.1]; exact a.slot
  refine .tree rfl (s.eval_cells z i) hj a.port_leaves ?_
  rw [eval_port_len]
  simp only [port, a.fields.2.2.1, a.fields.2.2.2]
  rfl

theorem route_left (lt : s.layer.eval z (arg i) < s.H z + 2) (h : s.square.Matches z i g) :
    s.route.Matches z i g := by
  apply select_matches (p := s.square) (q := s.port) rfl
  rwa [eval_last, ite_eq_left lt]

theorem At.route_right (a : s.At z i (s.H z + 2) u j) :
    s.route.Matches z i (s.portSlot z (s.H z + 2) u j) := by
  apply select_matches (p := s.square) (q := s.port) rfl
  rw [eval_last, a.fields.1, ite_eq_right (Nat.lt_irrefl _)]
  exact a.port_matches

theorem route_input (hi : i < (s.table z).inputs) : s.route.Matches z i (.inp i) := by
  apply route_left _ (input_matches hi)
  change (i - s.prefixLen.eval z (arg i)) / s.cells.eval z (arg i) /
    (Rows.columns s.n.wk).eval z (arg i) < _
  rw [eval_prefix, Nat.sub_eq_zero_of_le (Nat.le_of_lt hi), Nat.zero_div, Nat.zero_div]
  omega

#print axioms At.port_leaves
#print axioms At.port_matches
#print axioms At.route_right
#print axioms route_input

end CCV.TreeCursor.Shape
