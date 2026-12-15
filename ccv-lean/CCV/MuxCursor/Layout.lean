import CCV.MuxCursor.Load
import CCV.MuxCursor.Data
import CCV.MuxCursor.Lane
import CCV.IndexExpr.Shape

namespace CCV.MuxCursor.Graph
open Registers Replay Sharing SeriesDag RowLayout IndexExpr
open CCV.IndexExpr.Shape (dim)
open CCV.MuxCursor.Plan (closed eval_closed)

variable (S : Shape)

def first (z : Nat) := Mux.startAt (dim S.w z) (dim S.n z) (dim S.m z) (dim S.cap z)
def size (z : Nat) := Mux.span (dim S.n z)
def idAt (z p j : Nat) := Mux.gateNo (dim S.w z) (dim S.n z) (dim S.m z) (dim S.cap z) p j
def InMux (z i : Nat) : Prop := first S z ≤ i ∧ i < (S.family z).size

def boundary : Expr 1 := closed (Sizes.front (.ofExpr S.w) (.ofExpr S.n) (.ofExpr S.m) +
  Sizes.data (.ofExpr S.n) (.ofExpr S.cap)).term

def span : Expr 1 := closed (Sizes.mux (11 * Form.ofExpr S.n)).slots.term
def owns : Expr 1 := .iteLt .idNo (boundary S) 0 <|
  .iteLt .idNo (closed (graphSize S.w S.n S.m S.cap)) 1 0

theorem eval_boundary (z : Nat) (x : Bank 1) : (boundary S).eval z x = first S z := by
  rw [boundary, eval_closed]
  exact (Sizes.front (.ofExpr S.w) (.ofExpr S.n) (.ofExpr S.m) +
    Sizes.data (.ofExpr S.n) (.ofExpr S.cap)).spec z (fun _ => 0)

theorem eval_span (z : Nat) (x : Bank 1) : (span S).eval z x = size S z := by
  rw [span, eval_closed]
  exact (Sizes.mux (11 * Form.ofExpr S.n)).slots.spec z (fun _ => 0)

theorem owns_iff (z i : Nat) : 0 < (owns S).eval z (arg i) ↔ InMux S z i := by
  have hg : (closed (graphSize S.w S.n S.m S.cap)).eval z (arg i) = (S.family z).size := by
    rw [eval_closed]; exact eval_graphSize S.w S.n S.m S.cap z (fun _ => 0)
  change 0 < (if i < (boundary S).eval z (arg i) then 0 else
    if i < (closed (graphSize S.w S.n S.m S.cap)).eval z (arg i) then 1 else 0) ↔ _
  rw [eval_boundary, hg, InMux]
  split
  · omega
  · split <;> omega

/-- All expressions are generated from the four size expressions. The bus
    indices are not values read from the description or from an advice tape. -/
def plan : Plan :=
  let w : Expr 7 := closed S.w
  let n : Expr 7 := closed S.n
  let m : Expr 7 := closed S.m
  let cap : Expr 7 := closed S.cap
  let delta := Expr.idNo - boundary S
  let j := delta % span S
  { port := delta / span S
    count := 11 * S.n
    cells := span S
    base := Expr.idNo - j
    pos := j
    head := Rows.portBus w n m (.var 0) 0
    addr := Rows.portBus w n m (.var 0) (1 + .var 3)
    data := Data.pin w n m cap (.var 3) }

def program : Code := (plan S).code S.degree

def wire (z p : Nat) : Bus :=
  let n := dim S.n z
  Encoded.muxWire (11*n) (portBus n (terminal (dim S.w z) n (dim S.m z)) p)
    (Lane.data (dim S.w z) n (dim S.m z) (dim S.cap z))

theorem wired (z p : Nat) : (plan S).Wired z p (11*dim S.n z) (wire S z p) := by
  constructor
  · rfl
  · intro x hx
    change (Rows.portBus (closed S.w) (closed S.n) (closed S.m) (.var 0) 0).eval z x = _
    rw [Rows.eval_portBus, eval_closed, eval_closed, eval_closed, wire, Encoded.muxWire]
    simp only [Expr.eval, hx, Nat.zero_lt_one, Nat.lt_add_right, ite_true]
    rfl
  · intro x hx hu
    change (Rows.portBus (closed S.w) (closed S.n) (closed S.m) (.var 0) (1 + .var 3)).eval z x = _
    rw [Rows.eval_portBus, eval_closed, eval_closed, eval_closed, wire, Encoded.muxWire,
      ite_eq_left (Nat.add_lt_add_left hu 1)]
    rw [← hx]
    rfl
  · intro x _ hu
    change (Data.pin (closed S.w) (closed S.n) (closed S.m) (closed S.cap) (.var 3)).eval z x = _
    rw [Data.eval_pin, eval_closed, eval_closed, eval_closed, eval_closed, wire, Encoded.muxWire,
      ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left, ite_eq_left hu]
    rfl

variable {S} {z i p j : Nat}

theorem inside (hp : p < 2*dim S.n z) (hj : j < size S z) : InMux S z (idAt S z p j) :=
  Lane.bounds (dim S.w z) (dim S.m z) (dim S.cap z) hp hj

theorem coordinates (S : Shape) (z p : Nat) (hj : j < size S z) :
    let x := arg (idAt S z p j)
    (plan S).port.eval z x = p ∧ (plan S).cells.eval z x = size S z ∧
    (plan S).base.eval z x = first S z + p * size S z ∧ (plan S).pos.eval z x = j := by
  intro x
  let i := idAt S z p j
  let d := i - (boundary S).eval z x
  let s := (span S).eval z x
  have hc : s = size S z := eval_span S z x
  have hd : d / s = p ∧ d % s = j := by
    rw [hc]
    unfold d
    rw [eval_boundary]
    exact Lane.div_mod (dim S.w z) (dim S.m z) (dim S.cap z) p hj
  change d / s = p ∧ s = size S z ∧ i - d % s = first S z + p * size S z ∧ d % s = j
  exact ⟨hd.1, hc, by rw [hd.2]; exact Nat.add_sub_cancel _ _, hd.2⟩

theorem lane_spec (hp : p < 2*dim S.n z) (hj : j < size S z) :
    (program S).Spec z (idAt S z p j) ((S.family z).gate (idAt S z p j)) := by
  have hi := Nat.lt_of_lt_of_le (inside hp hj).2 (S.gates z)
  obtain ⟨port, cells, base, pos⟩ := coordinates S z p hj
  rw [Shape.family, idAt, Lane.block_gate (dim S.w z) (dim S.m z) (dim S.cap z) hp hj]
  exact (wired S z p).spec (h := Encoded.muxHeight (11*dim S.n z)) hi port cells base pos hj

theorem spec (h : InMux S z i) : (program S).Spec z i ((S.family z).gate i) := by
  obtain ⟨p, j, hp, hj, eq⟩ := (Lane.range_iff (dim S.w z) (dim S.n z) (dim S.m z)
    (dim S.cap z) i).mp h
  rw [eq]
  exact lane_spec (S := S) (z := z) hp hj

#print axioms owns_iff
#print axioms wired
#print axioms coordinates
#print axioms lane_spec
#print axioms spec

end CCV.MuxCursor.Graph
