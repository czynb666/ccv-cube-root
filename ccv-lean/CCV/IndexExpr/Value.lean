import CCV.IndexExpr.Rows
import CCV.IndexExpr.Stages
import CCV.SeriesDag.Address

namespace CCV.IndexExpr
open Registers SeriesDag
variable {v : Nat}

namespace Sizes

private theorem count_cubes (c k : Nat) :
    total (fun i => if c < i^3 then 0 else 1) k = min k (Capacity.blocks c) := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total, ih]
    have := Capacity.blocks_le (n := c) (k := k)
    split <;> omega

/-- Count the integers starting at zero whose cubes are at most the cap.
    The empty network still needs one block. -/
def blocks (c : Form v) : Form v :=
  let i : Expr (v+1) := .var 0
  ⟨.sum (c.term + 1) (.iteLt c.term.wk (i.powC 3) 0 1), fun z s => Capacity.blocks (c.val z s), by
    intro z s
    have body (j : Nat) :
        (Expr.iteLt c.term.wk (i.powC 3) 0 1).eval z (push j s) =
          (if c.val z s < j^3 then 0 else 1) := by
      rw [Expr.eval, Expr.eval_powC, Expr.eval_wk, c.spec]
      rfl
    rw [Expr.eval, funext body]
    change total _ (c.term.eval z s + 1) = _
    rw [c.spec, count_cubes, Nat.min_eq_right (Encoded.blocks_bound _)]⟩

def mux (M : Form v) : Level v := ((Level.ceil M.rounds).plus (.fixed 3)).plus (.ceil M)

def data (n cap : Form v) : Form v :=
  Form.named (fun z s => Dynamic.runN (11*n.val z s)
      (BooleanValue.rounds (min (n.val z s) (cap.val z s))))
    (bank (11*n) (4096 * blocks (n.least cap)))

def front (w n m : Form v) : Form v :=
  ⟨Rows.inputs w.term n.term m.term + Rows.cost w.term n.term m.term,
    fun z s => RowLayout.inputs (w.val z s) (n.val z s) (m.val z s) +
      RowLayout.cost (w.val z s) (n.val z s) (m.val z s), by
    intro z s
    change (Rows.inputs _ _ _).eval z s + (Rows.cost _ _ _).eval z s = _
    rw [Rows.eval_inputs, Rows.eval_cost, w.spec, n.spec, m.spec]⟩

def value (w n m cap p : Form v) : Form v :=
  let width := (mux (11*n)).slots
  let base := front w n m + data n cap
  Form.named (fun z s => Encoded.valuePin (w.val z s) (n.val z s) (m.val z s)
    (cap.val z s) (p.val z s)) (base + p * width + (width - 1))

def graph (w n m cap : Form v) : Form v :=
  let size := front w n m + (data n cap + (2*n) * (mux (11*n)).slots)
  Form.named (fun z s => (Encoded.graph (w.val z s) (n.val z s) (m.val z s) (cap.val z s)).size)
    size (by
      intro z s
      rw [(Encoded.graph_size _ _ _ _).2, (RowLayout.size_exact _ _ _ _).2]
      rfl)

theorem eval_blocks (c : Form v) (z : Nat) (s : Bank v) :
    (blocks c).term.eval z s = Capacity.blocks (c.val z s) := (blocks c).spec z s

end Sizes

def valuePin (w n m cap p : Expr v) : Expr v :=
  (Sizes.value (.ofExpr w) (.ofExpr n) (.ofExpr m) (.ofExpr cap) (.ofExpr p)).term

def graphSize (w n m cap : Expr v) : Expr v :=
  (Sizes.graph (.ofExpr w) (.ofExpr n) (.ofExpr m) (.ofExpr cap)).term

theorem eval_valuePin (w n m cap p : Expr v) (z : Nat) (s : Bank v) :
    (valuePin w n m cap p).eval z s = Encoded.valuePin (w.eval z s) (n.eval z s)
      (m.eval z s) (cap.eval z s) (p.eval z s) :=
  (Sizes.value (.ofExpr w) (.ofExpr n) (.ofExpr m) (.ofExpr cap) (.ofExpr p)).spec z s

theorem eval_values (w n m cap p : Expr v) (z : Nat) (s : Bank v) :
    (valuePin w n m cap p).eval z s = Encoded.values (w.eval z s) (n.eval z s)
      (m.eval z s) (cap.eval z s) (p.eval z s) := by
  rw [eval_valuePin, Encoded.values_eq]

theorem eval_graphSize (w n m cap : Expr v) (z : Nat) (s : Bank v) :
    (graphSize w n m cap).eval z s =
      (Encoded.graph (w.eval z s) (n.eval z s) (m.eval z s) (cap.eval z s)).size :=
  (Sizes.graph (.ofExpr w) (.ofExpr n) (.ofExpr m) (.ofExpr cap)).spec z s

#print axioms Sizes.eval_blocks
#print axioms eval_valuePin
#print axioms eval_values
#print axioms eval_graphSize

end CCV.IndexExpr
