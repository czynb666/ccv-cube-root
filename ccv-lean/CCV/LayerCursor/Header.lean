import CCV.LayerCursor.Depth
import CCV.LayerCursor.Lift
import CCV.LayerCursor.Normalize

namespace CCV.LayerCursor
open IndexExpr Replay SeriesDag
open IndexExpr.Shape (dim)

def depthExpr (S : Shape) : Expr 0 := Depth.formula S.w S.n S.m S.cap

theorem Represents.depth_eq {S : Shape} {z w n m cap : Nat} (h : Represents S z w n m cap) :
    dim (depthExpr S) z = Encoded.depthBound w n m cap :=
  (Depth.eval_formula S.w S.n S.m S.cap z (fun _ => 0)).trans h.depth

namespace Header

inductive Field where
  | original | depth | last | count

def key : Field → Nat
  | .original => 0
  | .depth => 1
  | .last => 2
  | .count => 3

def answer (C : Dag) (d : Nat) : Field → Nat
  | .original => C.size
  | .depth => d
  | .last => BooleanGraph.height C d
  | .count => (BooleanGraph.bounded C d).size

/-- A finite program for all layout parameters, including the endpoint of
    the interval of legal gate queries. No DAG occurs in the program. -/
def menu (S : Shape) (d : Expr 0) : Expr 1 :=
  let size := Form.ofExpr (Lift.extent S)
  let last := (Form.ofExpr d).least size
  let count := (last + 1) * size
  .iteLt .idNo 1 size.term.wk (.iteLt .idNo 2 d.wk (.iteLt .idNo 3 last.term.wk count.term.wk))

private theorem read (e : Expr 0) (z i : Nat) : e.wk.eval z (arg i) = dim e z :=
  e.eval_rename Fin.succ z (fun _ => 0) (arg i) (fun j => j.elim0)

theorem eval (S : Shape) (d : Expr 0) (z : Nat) (q : Field) :
    (menu S d).eval z (arg (key q)) = answer (S.family z) (dim d z) q := by
  let size := Form.ofExpr (Lift.extent S)
  let last := (Form.ofExpr d).least size
  let count := (last + 1) * size
  have h : dim last.term z = BooleanGraph.height (S.family z) (dim d z) := by
    rw [BooleanGraph.height, ← Lift.extent_eq]
    exact last.spec z (fun _ => 0)
  have e : dim count.term z = (BooleanGraph.bounded (S.family z) (dim d z)).size := by
    have eq : dim count.term z = (dim last.term z + 1) * dim (Lift.extent S) z := by
      unfold dim
      rw [last.spec]
      exact count.spec z (fun _ => 0)
    rw [eq, h, Lift.extent_eq]
    rfl
  change (if key q < 1 then (Lift.extent S).wk.eval z (arg (key q)) else
    if key q < 2 then d.wk.eval z (arg (key q)) else
    if key q < 3 then last.term.wk.eval z (arg (key q)) else count.term.wk.eval z (arg (key q))) = _
  rw [read, read, read, read, h, e, Lift.extent_eq]
  cases q <;> rfl

def code (S : Shape) := (menu S (depthExpr S)).pin
def exponent (S : Shape) := (code S).exponent 2

variable {S : Shape} {z w n m cap k : Nat}

theorem actual (h : Represents S z w n m cap) (q : Field) :
    (code S).eval z (arg (key q)) =
      .inp (answer (Encoded.graph w n m cap) (Encoded.depthBound w n m cap) q) := by
  rw [code, Expr.pin, GateExpr.eval, eval, h.graph, h.depth_eq]

theorem run (h : Represents S z w n m cap) (hk : exponent S ≤ k) (q : Field) :
    let a := code S
    let W := k * sizeBits z
    let r := answer (Encoded.graph w n m cap) (Encoded.depthBound w n m cap) q
    Run a.gen.step a.gen.cost ((a.regs*k+1)*sizeBits z)
      (a.gen.start (parameter z) none (word W (key q))) (a.gen.stop .inp (word W r)) ∧
      num (word W r) = r := by
  have hi : key q < (z+2)^2 := Nat.lt_of_lt_of_le (by cases q <;> decide : key q < 2^2)
    (Nat.pow_le_pow_left (by omega) 2)
  have hp : 0 < k := Nat.le_trans (Nat.le_max_left ..) hk
  have hr : 2 ≤ k := Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) hk
  have he : (menu S (depthExpr S)).degree 2 ≤ k :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)) hk
  have out := ((menu S (depthExpr S)).small_of_bound 2 z (arg (key q)) (fun _ => hi)
    (Expr.fit_degree z he)).lt
  rw [eval, h.graph, h.depth_eq] at out
  have t := (code S).at_id 2 hk hi
  rw [actual h] at t
  exact ⟨t.root_run (Nat.lt_of_lt_of_le hi (Expr.fit_degree z hr))
    (Registers.param_fits z hp) (Registers.log_budget ..), num_word out⟩

#print axioms eval
#print axioms actual
#print axioms run

end Header
end CCV.LayerCursor
