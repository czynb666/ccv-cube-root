import CCV.BooleanGraph
import CCV.IndexExpr.Port
import CCV.IndexExpr.Shape

namespace CCV.LayerCursor.Address
open IndexExpr Registers Replay
open CCV.IndexExpr.Shape (dim)

/-- The size tape supplies all dimensions. Only the port varies per query. -/
def request (q : Port) : Nat := q.number * 3 + q.tag

private def offset (d size : Expr 0) : Expr 0 :=
  let s := Form.ofExpr size
  ((Form.ofExpr d).least s * s).term

def selector (S : Shape) (d : Expr 0) : Expr 1 :=
  let base := offset d (graphSize S.w S.n S.m S.cap)
  base.wk + Port.select S.w.wk S.n.wk S.m.wk S.cap.wk (Expr.idNo / 3) (Expr.idNo % 3)

private theorem eval_closed (e : Expr 0) (z : Nat) (x : Bank 1) :
    e.wk.eval z x = dim e z :=
  e.eval_rename Fin.succ z (fun _ => 0) x (fun i => i.elim0)

private theorem eval_offset (d size : Expr 0) (z : Nat) :
    dim (offset d size) z = min (dim d z) (dim size z) * dim size z :=
  ((Form.ofExpr d).least (.ofExpr size) * Form.ofExpr size).spec z (fun _ => 0)

private theorem eval_select (w n m c : Expr 1) (z : Nat) (q : Port) :
    let x := arg (request q)
    (Port.select w n m c (Expr.idNo / 3) (Expr.idNo % 3)).eval z x =
      q.address (w.eval z x) (n.eval z x) (m.eval z x) (c.eval z x) := by
  intro x
  let p := Expr.idNo / 3
  have hp : p.eval z x = q.number := (Sharing.lane_unpack q.number q.tag_lt).1
  have ht : request q % 3 = q.tag := (Sharing.lane_unpack q.number q.tag_lt).2
  change (if request q % 3 < 1 then (Rows.flag w n m).eval z x else
    if request q % 3 < 2 then (Rows.present w n m p).eval z x else
      (valuePin w n m c p).eval z x) = _
  rw [Rows.eval_flag, Rows.eval_present, eval_valuePin, hp, ht]
  cases q <;> rfl

variable (S : Shape) (d : Expr 0)

theorem eval_selector (z : Nat) (q : Port) :
    (selector S d).eval z (arg (request q)) = BooleanGraph.pin (S.family z) (dim d z)
      (q.address (dim S.w z) (dim S.n z) (dim S.m z) (dim S.cap z)) := by
  have hs : dim (graphSize S.w S.n S.m S.cap) z = (S.family z).size :=
    eval_graphSize S.w S.n S.m S.cap z (fun _ => 0)
  let x := arg (request q)
  change (offset d (graphSize S.w S.n S.m S.cap)).wk.eval z x +
    (Port.select S.w.wk S.n.wk S.m.wk S.cap.wk (Expr.idNo / 3) (Expr.idNo % 3)).eval z x = _
  rw [eval_closed, eval_offset, hs, eval_select, eval_closed, eval_closed, eval_closed, eval_closed]
  rfl

variable {z k : Nat} {q : Port}

/-- Even the unlayered graph has room for all three tags in each output block.
    The flag uses ID zero and needs no output block. -/
theorem request_lt_size (h : q.Valid (dim S.n z)) : request q < (S.family z).size := by
  by_cases hf : q = .flag
  · subst q
    exact Nat.zero_lt_of_lt (Port.visible (dim S.w z) (dim S.m z) (dim S.cap z) h).1
  have hp : q.number < 2 * dim S.n z := by
    cases q with
    | flag => exact False.elim (hf rfl)
    | present p | value p => exact h
  have hs : 3 ≤ Mux.span (dim S.n z) := by
    unfold Mux.span SeriesDag.Encoded.muxN Sharing.slots
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 2 ≤ SeriesDag.Encoded.muxHeight (11 * dim S.n z) + 1 by
        unfold SeriesDag.Encoded.muxHeight; omega)) 1
  rw [Shape.family, Mux.size]
  exact Nat.lt_of_lt_of_le (Sharing.lane_bound hp q.tag_lt)
    (Nat.le_trans (Nat.mul_le_mul_left _ hs) (Nat.le_add_left ..))

theorem request_lt (h : q.Valid (dim S.n z)) : request q < (z+2)^S.degree :=
  Nat.lt_of_lt_of_le (request_lt_size S h) (S.gates z)

/-- The address is in range even if the layer count is too small to
    preserve the requested gate's value. -/
theorem pin_lt (h : q.Valid (dim S.n z)) :
    BooleanGraph.pin (S.family z) (dim d z)
      (q.address (dim S.w z) (dim S.n z) (dim S.m z) (dim S.cap z)) <
    (BooleanGraph.bounded (S.family z) (dim d z)).size :=
  Sharing.lane_bound (Nat.lt_succ_self (BooleanGraph.height (S.family z) (dim d z)))
    (Port.visible (dim S.w z) (dim S.m z) (dim S.cap z) h).1

def exponent := (selector S d).pin.exponent S.degree

theorem fits (h : q.Valid (dim S.n z)) (hk : exponent S d ≤ k) :
    let w := k * sizeBits z
    request q < 2^w ∧ BooleanGraph.pin (S.family z) (dim d z)
      (q.address (dim S.w z) (dim S.n z) (dim S.m z) (dim S.cap z)) < 2^w := by
  have hi := request_lt S h
  have hr : S.degree ≤ k := Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) hk
  have he : (selector S d).degree S.degree ≤ k :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)) hk
  rw [← eval_selector]
  exact ⟨Nat.lt_of_lt_of_le hi (Expr.fit_degree z hr),
    ((selector S d).small_of_bound S.degree z (arg (request q)) (fun _ => hi) (Expr.fit_degree z he)).lt⟩

/-- The same program can use the larger word width of a gate generator. -/
theorem run (h : q.Valid (dim S.n z)) (hk : exponent S d ≤ k) :
    let a := (selector S d).pin
    let w := k * sizeBits z
    let u := BooleanGraph.pin (S.family z) (dim d z)
      (q.address (dim S.w z) (dim S.n z) (dim S.m z) (dim S.cap z))
    Run a.gen.step a.gen.cost ((a.regs * k + 1) * sizeBits z)
      (a.gen.start (parameter z) none (word w (request q))) (a.gen.stop .inp (word w u)) := by
  have hp : 0 < k := Nat.le_trans (Nat.le_max_left ..) hk
  rw [← eval_selector]
  exact ((selector S d).pin.at_id S.degree hk (request_lt S h)).root_run
    (fits S d h hk).1 (param_fits z hp) (log_budget ..)

#print axioms eval_selector
#print axioms request_lt_size
#print axioms request_lt
#print axioms pin_lt
#print axioms fits
#print axioms run

end CCV.LayerCursor.Address
