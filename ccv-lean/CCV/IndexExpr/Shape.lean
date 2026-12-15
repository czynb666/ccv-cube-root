import CCV.IndexExpr.MuxQuery

namespace CCV.IndexExpr
open Registers Replay RowLayout SeriesDag

/-- A family whose physical layout is independent of the requested gate.
    The sole size parameter is `z`; no dimension depends on its query ID. -/
structure Shape where
  w : Expr 0
  n : Expr 0
  m : Expr 0
  cap : Expr 0

namespace Shape

def dim (a : Expr 0) (z : Nat) := a.eval z (fun _ => 0)

private theorem eval_dim (a : Expr 0) (z i : Nat) : a.wk.eval z (arg i) = dim a z := by
  rw [Expr.eval_wk]
  exact congrArg (fun s => a.eval z s) (funext fun j => Fin.elim0 j)

def family (S : Shape) (z : Nat) := Encoded.graph (dim S.w z) (dim S.n z) (dim S.m z) (dim S.cap z)
def value (S : Shape) (z p : Nat) := Encoded.valuePin (dim S.w z) (dim S.n z) (dim S.m z) (dim S.cap z) p
def port (S : Shape) : Expr 1 := valuePin S.w.wk S.n.wk S.m.wk S.cap.wk .idNo
def degree (S : Shape) := (graphSize S.w S.n S.m S.cap).degree 0

def program (S : Shape) (rest : GateExpr 1) := Mux.plug S.w.wk S.n.wk S.m.wk S.cap.wk rest
def known (S : Shape) (z i : Nat) :=
  Mux.Known (dim S.w z) (dim S.n z) (dim S.m z) (dim S.cap z) i

variable (S : Shape) {z i p : Nat}

theorem gates (z : Nat) : (S.family z).size ≤ (z+2)^S.degree := by
  let e := graphSize S.w S.n S.m S.cap
  have h := (e.small_of_bound 0 z (fun _ => 0) (fun j => Fin.elim0 j) (Nat.le_refl _)).lt
  unfold e at h
  rw [eval_graphSize] at h
  exact Nat.le_of_lt h

theorem inputs_le (z : Nat) : (S.family z).inputs ≤ (z+2)^S.degree := by
  refine Nat.le_trans ?_ (S.gates z)
  unfold family
  rw [(Encoded.graph_size _ _ _ _).1, Mux.size, Mux.startAt]
  exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))

theorem port_id (h : p < 2 * dim S.n z) : p < (z+2)^S.degree := by
  have hs := real_scale (dim S.w z) (dim S.n z) (dim S.m z)
  unfold Encoding.scale at hs
  have hl := S.inputs_le z
  rw [family, (Encoded.graph_size _ _ _ _).1] at hl
  omega

theorem eval_port (z p : Nat) : S.port.eval z (arg p) = S.value z p := by
  rw [port, eval_valuePin, eval_dim, eval_dim, eval_dim, eval_dim]
  rfl

theorem port_run (h : p < 2 * dim S.n z) : S.port.Returns S.degree z p (S.value z p) := by
  rw [← S.eval_port]
  exact S.port.returns S.degree (S.port_id h)

theorem program_eq (rest : GateExpr 1) (hi : i < (S.family z).size)
    (h : ¬ S.known z i → rest.eval z (arg i) = (S.family z).gate i) :
    (S.program rest).eval z (arg i) = (S.family z).gate i := by
  have t := Mux.plug_ok S.w.wk S.n.wk S.m.wk S.cap.wk rest z i
  dsimp only at t
  rw [eval_dim, eval_dim, eval_dim, eval_dim] at t
  exact t hi h

/-- Runtime correctness on a nontrivial subset of physical IDs, for every
    continuation. No generator or resource certificate is required. -/
theorem run (rest : GateExpr 1) (hi : i < (S.family z).size) (hk : S.known z i) (q : Option Bool) :
    let a := S.program rest
    let w := a.width S.degree z
    let g := (S.family z).gate i
    Run a.gen.step a.gen.cost (a.budget S.degree z) (a.gen.start (parameter z) q (word w i))
      (a.gen.stop g.tag (g.out w q)) := by
  have h := S.program_eq rest hi (fun bad => False.elim (bad hk))
  have r := (S.program rest).run S.degree (Nat.lt_of_lt_of_le hi (S.gates z)) q
  rw [h] at r
  exact r

theorem value_lt (h : p < 2 * dim S.n z) : S.value z p < (S.family z).size := by
  have hval := (Encoded.graph_outputs (dim S.w z) (dim S.n z) (dim S.m z) (dim S.cap z)).2.2 p h
  rw [Encoded.values_eq] at hval
  exact hval.1

/-- The ID is the actual data pin, not a port number or relative offset. -/
theorem value_run (h : p < 2 * dim S.n z) (q : Option Bool) :
    let a := S.program (.lit false)
    let w := a.width S.degree z
    let i := S.value z p
    let g := (S.family z).gate i
    Run a.gen.step a.gen.cost (a.budget S.degree z) (a.gen.start (parameter z) q (word w i))
      (a.gen.stop g.tag (g.out w q)) := by
  exact S.run (.lit false) (S.value_lt h) (Mux.known_value ..) q

/-- Only a complement implementation yields uniformity of the *whole* DAG. -/
theorem uniform (rest : GateExpr 1) (hr : ∀ z i, i < (S.family z).size → ¬ S.known z i →
    rest.eval z (arg i) = (S.family z).gate i) :
    let a := S.program rest
    LogUniform a.gen S.family (a.exponent S.degree) (a.regs * a.exponent S.degree + 1) :=
  (S.program rest).uniform S.degree S.gates S.inputs_le fun z i hi => S.program_eq rest hi (hr z i hi)

#print axioms gates
#print axioms port_run
#print axioms run
#print axioms value_run
#print axioms uniform

end Shape
end CCV.IndexExpr
