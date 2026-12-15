import CCV.IndexExpr.Value
import CCV.MuxCursor.DataRoot

namespace CCV.MuxCursor.Data
open IndexExpr SeriesDag RowLayout
variable {v : Nat}

/-- The compare lane follows the iteration, the aligned bank and one shared unit. -/
private def address (w n m cap t : Form v) : Form v :=
  let M := 11*n
  let h := 4096 * Sizes.blocks (n.least cap)
  let B := 40 * ((8+M+h-1).log + 1)
  let a := B + 2*h
  let stride := Sizes.borrow (.bits a)
  let b := Sizes.front w n m + Sizes.iterate M B h + M * Sizes.align B h + Sizes.wires a
  Form.named (fun z x => runRoot (inputs (w.val z x) (n.val z x) (m.val z x) +
    cost (w.val z x) (n.val z x) (m.val z x)) (11*n.val z x)
    (BooleanValue.rounds (min (n.val z x) (cap.val z x))) (t.val z x))
    (b + t * stride + (stride - 1))

def pin (w n m cap t : Expr v) : Expr v :=
  (address (.ofExpr w) (.ofExpr n) (.ofExpr m) (.ofExpr cap) (.ofExpr t)).term

theorem eval_pin (w n m cap t : Expr v) (z : Nat) (x : Registers.Bank v) :
    (pin w n m cap t).eval z x =
      (Dynamic.runB (11*n.eval z x) (BooleanValue.rounds (min (n.eval z x) (cap.eval z x)))
        (pins (n.eval z x) (terminal (w.eval z x) (n.eval z x) (m.eval z x)))
        (inputs (w.eval z x) (n.eval z x) (m.eval z x) +
          cost (w.eval z x) (n.eval z x) (m.eval z x))).out (t.eval z x) :=
  ((address (.ofExpr w) (.ofExpr n) (.ofExpr m) (.ofExpr cap) (.ofExpr t)).spec z x).trans
    (runB_root (run_size (w.eval z x) (n.eval z x) (m.eval z x) (cap.eval z x)) (t.eval z x)).symm

theorem pin_bounds (w n m cap t : Expr v) (z : Nat) (x : Registers.Bank v)
    (ht : t.eval z x < 11*n.eval z x) :
    let b := inputs (w.eval z x) (n.eval z x) (m.eval z x) + cost (w.eval z x) (n.eval z x) (m.eval z x)
    let h := BooleanValue.rounds (min (n.eval z x) (cap.eval z x))
    b ≤ (pin w n m cap t).eval z x ∧ (pin w n m cap t).eval z x < b + Dynamic.runN (11*n.eval z x) h := by
  intro b h
  rw [eval_pin]
  exact data_bounds (w.eval z x) (n.eval z x) (m.eval z x) (cap.eval z x) ht

#print axioms eval_pin
#print axioms pin_bounds

end CCV.MuxCursor.Data
