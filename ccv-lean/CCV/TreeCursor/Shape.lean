import CCV.TreeCursor.Sheet
import CCV.TreeCursor.Uniform
import CCV.IndexExpr.Rows

namespace CCV.TreeCursor
open Registers Replay Sharing IndexExpr

/-- Closed size expressions depend on the size parameter, not the gate ID. -/
structure Shape where
  w : Expr 0
  n : Expr 0
  m : Expr 0

namespace Shape

def value (e : Expr 0) (z : Nat) := e.eval z Fin.elim0

theorem eval_closed (e : Expr 0) (z : Nat) (x : Bank 1) : e.wk.eval z x = value e z :=
  e.eval_rename Fin.succ z Fin.elim0 x (fun i => i.elim0)

variable (s : Shape)

def W := value s.w
def N := value s.n
def M := value s.m

def table (z : Nat) := Sheet.layout (s.W z) (s.N z) (s.M z)
def family (z : Nat) := Sheet.dag (s.W z) (s.N z) (s.M z)
def original (z cap : Nat) := RowLayout.dag (s.W z) (s.N z) (s.M z) cap
def H (z : Nat) := Encoding.height (s.W z) (s.N z) (s.M z)

def volume : Expr 0 := Rows.inputs s.w s.n s.m + Rows.gates s.w s.n s.m
def power := s.volume.degree 0

theorem eval_volume (z : Nat) : value s.volume z = (s.family z).size := by
  change (Rows.inputs s.w s.n s.m).eval z Fin.elim0 + (Rows.gates s.w s.n s.m).eval z Fin.elim0 = _
  rw [Rows.eval_inputs, Rows.eval_gates]
  rfl

theorem size (z : Nat) : (s.family z).size < (z+2)^s.power := by
  rw [← s.eval_volume]
  exact (s.volume.small_of_bound 0 z Fin.elim0 (fun i => i.elim0) (Nat.le_refl _)).lt

theorem inputs (z : Nat) : (s.family z).inputs ≤ (z+2)^s.power :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_lt (s.size z))

def prefixLen := Rows.inputs s.w.wk s.n.wk s.m.wk
def cells := Rows.patchSlots s.w.wk s.n.wk s.m.wk
def layer := Sheet.layer s.w.wk s.n.wk s.m.wk Expr.idNo
def lane := Sheet.lane s.w.wk s.n.wk s.m.wk Expr.idNo
def pos := Sheet.pos s.w.wk s.n.wk s.m.wk Expr.idNo
def base := Sheet.base s.w.wk s.n.wk s.m.wk Expr.idNo
def row := s.lane / Rows.pitch s.n.wk
def col := s.lane % Rows.pitch s.n.wk
def last := Rows.height s.w.wk s.n.wk s.m.wk + 2

theorem eval_prefix (z i : Nat) : s.prefixLen.eval z (arg i) = (s.table z).inputs := by
  rw [prefixLen, Rows.eval_inputs, eval_closed, eval_closed, eval_closed]
  rfl

theorem eval_cells (z i : Nat) : s.cells.eval z (arg i) = slots (s.table z).height := by
  rw [cells, Rows.eval_patchSlots, eval_closed, eval_closed, eval_closed]
  rfl

theorem eval_last (z i : Nat) : s.last.eval z (arg i) = s.H z + 2 := by
  change (Rows.height s.w.wk s.n.wk s.m.wk).eval z (arg i) + 2 = _
  rw [Rows.eval_height, eval_closed, eval_closed, eval_closed]
  rfl

structure At (z i t u j : Nat) : Prop where
  addr : i = (s.table z).base t u + j
  lane : u < (s.table z).width
  slot : j < slots (s.table z).height

variable {s} {z i t u j : Nat}

theorem At.fields (a : s.At z i t u j) :
    s.layer.eval z (arg i) = t ∧ s.lane.eval z (arg i) = u ∧
    s.pos.eval z (arg i) = j ∧ s.base.eval z (arg i) = (s.table z).base t u := by
  have e := Sheet.eval_fields s.w.wk s.n.wk s.m.wk Expr.idNo z (arg i) (t := t) (u := u) (j := j)
  simp only [eval_closed] at e
  exact e a.addr a.lane a.slot

theorem At.coords (a : s.At z i t u j) :
    s.row.eval z (arg i) = u / RowLayout.pitch (s.N z) ∧
    s.col.eval z (arg i) = u % RowLayout.pitch (s.N z) := by
  change s.lane.eval z (arg i) / (Rows.pitch s.n.wk).eval z (arg i) = _ ∧
    s.lane.eval z (arg i) % (Rows.pitch s.n.wk).eval z (arg i) = _
  rw [a.fields.2.1, Rows.eval_pitch, eval_closed]
  exact ⟨rfl, rfl⟩

theorem At.internal (a : s.At z i t u j) : (s.table z).inputs ≤ i := by
  rw [a.addr, Layers.base]
  omega

theorem At.lt (a : s.At z i t u j) (ht : t < s.H z + 3) : i < (s.family z).size := by
  rw [a.addr]
  exact (s.table z).base_lt ht a.lane a.slot

theorem unpack (lo : (s.table z).inputs ≤ i) (hi : i < (s.family z).size) :
    ∃ t u j, s.At z i t u j ∧ t < s.H z + 3 := by
  obtain ⟨ht, hu, hj, he⟩ := (s.table z).unpack (k := s.H z + 3) lo hi
  exact ⟨_, _, _, ⟨he, hu, hj⟩, ht⟩

#print axioms eval_volume
#print axioms size
#print axioms At.fields
#print axioms At.coords
#print axioms unpack

end Shape
end CCV.TreeCursor
