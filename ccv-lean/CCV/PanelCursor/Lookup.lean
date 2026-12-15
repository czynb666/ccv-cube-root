import CCV.PanelCursor.Base
import CCV.MixedRoots.Front
import CCV.RowCursor.Code
import CCV.BuildCursor.Core

namespace CCV.PanelCursor.Lookup
open IndexExpr RowCursor BuildCursor Sharing MuxCursor

variable (m n N : E)

def cells : E := (MixedRoots.Front.patchSlots (.ofExpr m) (.ofExpr n) (.ofExpr N)).term
def stride : E := width n * cells m n N
def rel : E := Expr.idNo - inputs m n N
def layer : E := rel m n N / stride m n N
def lane : E := rel m n N % stride m n N / cells m n N
def pos : E := rel m n N % stride m n N % cells m n N
def row : E := lane m n N / pitch n
def col : E := lane m n N % pitch n

/-- Physical patch base counts padded gates; `offset` counts logical bits. -/
def base : E := inputs m n N + layer m n N * stride m n N + lane m n N * cells m n N
def cut : E := offset m n N (layer m n N)

def layout (z i : Nat) := MixedInput.plan (val z i m) (val z i n) (val z i N)

theorem eval_cells (z i : Nat) : val z i (cells m n N) = slots (layout m n N z i).height :=
  (MixedRoots.Front.patchSlots (.ofExpr m) (.ofExpr n) (.ofExpr N)).spec z (arg i)

theorem eval_stride (z i : Nat) : val z i (stride m n N) = (layout m n N z i).stride :=
  congrArg ((layout m n N z i).width * ·) (eval_cells m n N z i)

theorem eval_layer (z i : Nat) :
    val z i (layer m n N) = (i - (layout m n N z i).inputs) / (layout m n N z i).stride :=
  congrArg ((i - (layout m n N z i).inputs) / ·) (eval_stride m n N z i)

theorem eval_lane (z i : Nat) :
    let L := layout m n N z i
    val z i (lane m n N) = (i - L.inputs) % L.stride / slots L.height := by
  intro L
  change (i - L.inputs) % val z i (stride m n N) / val z i (cells m n N) = _
  rw [eval_stride, eval_cells]

theorem eval_pos (z i : Nat) :
    let L := layout m n N z i
    (pos m n N).eval z (arg i) = (i - L.inputs) % L.stride % slots L.height := by
  intro L
  change (i - L.inputs) % val z i (stride m n N) % val z i (cells m n N) = _
  rw [eval_stride, eval_cells]

theorem eval_base (z i : Nat) : (base m n N).eval z (arg i) =
    (layout m n N z i).base (val z i (layer m n N)) (val z i (lane m n N)) := by
  change (layout m n N z i).inputs + val z i (layer m n N) * val z i (stride m n N) +
    val z i (lane m n N) * val z i (cells m n N) = _
  rw [eval_stride, eval_cells, Layers.base]

def emit (e : Term 1) (r : Nat) : Code :=
  dispatch Expr.idNo (inputs m n N) (flat (.inp Expr.idNo) r)
    (e.code (inputs m n N) (cells m n N) (cut m n N) (cells m n N) (base m n N) (pos m n N) r)

theorem radius_le (e : Term 1) (r : Nat) : r ≤ (emit m n N e r).radius :=
  Nat.le_trans (flat_le ..) (Code.select_left ..)

variable {z i r : Nat}

/-- The compiler asks for the exact tree before the sheet clips it. The
    inner isolation of tape-only subterms remains part of that tree. -/
theorem query_spec (e : Term 1) (hi : i < (z+2)^r)
    (he : e.eval z (arg i) = MixedInput.schedule (val z i m) (val z i n) (val z i N)
      (val z i (layer m n N)) (val z i (row m n N)) (val z i (col m n N))) :
    (emit m n N e r).Spec z i ((layout m n N z i).query i) := by
  let L := layout m n N z i
  unfold emit
  apply dispatch_spec
  · intro hp
    rw [Layers.query, ite_eq_left (show i < L.inputs from hp)]
    exact flat_spec (.inp Expr.idNo) hi
  · intro hp
    rw [Layers.query, ite_eq_right (Nat.not_lt.mpr (show L.inputs ≤ i from hp))]
    have hs := e.spec (inputs m n N) (cells m n N) (cut m n N) (cells m n N)
      (base m n N) (pos m n N) r L (h := L.height) hi rfl (eval_cells m n N z i) (eval_cells m n N z i)
    rw [he] at hs
    have hb : Encoding.Circuit.clip (val z i (cut m n N))
        (MixedInput.schedule (val z i m) (val z i n) (val z i N)
          (val z i (layer m n N)) (val z i (row m n N)) (val z i (col m n N))) =
        L.body (val z i (layer m n N)) (val z i (lane m n N)) := rfl
    rw [hb, eval_base, eval_pos, eval_layer, eval_lane] at hs
    exact hs

#print axioms query_spec
end CCV.PanelCursor.Lookup
