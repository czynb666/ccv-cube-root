import CCV.IndexExpr.Value

namespace CCV.LayerCursor.Depth
open IndexExpr SeriesDag

variable {v : Nat}

private def latency (w n m : Expr v) : Form v :=
  let H := Rows.height (Rows.field w n) n m
  ⟨(H+3) * (16*H+52+1), fun z s => RowLayout.latency (w.eval z s) (n.eval z s) (m.eval z s), by
    intro z s
    change (H.eval z s + 3) * (16 * H.eval z s + 52 + 1) = _
    dsimp only [H]
    rw [Rows.eval_height, Rows.eval_field]
    rfl⟩

-- Word arithmetic uses log2 + 1, whereas series trees use Form.rounds.
private def wordRounds (W : Form v) : Form v := W.log + 1
private def choose : Form v := .const Sharing.chooseD
-- The comparisons uleD and ultD have the same depths as addD and subD, respectively.
private def add (H : Form v) : Form v := 2*H + 5
private def sub (H : Form v) : Form v := 2*H + 6
private def times (H : Form v) : Form v := 1 + H * add H

private def divide (W : Form v) : Form v :=
  let k := wordRounds W
  let H := 2*k + 4
  let mul := times H
  let inc := 1 + add H
  let ladder := 1 + k * (inc + mul)
  let approx := 1 + sub H + ladder + mul + 1
  let repair := inc + mul + add H + choose
  let lead := inc.greatest 1
  let branch := 3 + choose + (approx + repair)
  Form.named (fun z s => Sharing.divideD (W.val z s)) (1 + (lead + branch + k * choose))

private def zsum (W n : Form v) : Form v := n.rounds * add W.rounds

private def zdot (W n : Form v) : Form v :=
  let H := (2*W + n.rounds).rounds
  Form.named (fun z s => zdotD (W.val z s) (n.val z s)) (times H + n.rounds * add H)

private def series (B m : Form v) : Form v :=
  let W := Sizes.width B m
  let initial := 1 + sub W.rounds + Form.const imatPickD
  let dbl := zdot W m + 1 + add W.rounds
  let geom := initial + m.rounds * dbl
  let inv := zdot W B + choose + zsum W m + sub W.rounds
  let table := B * (inv + choose + choose + zdot W m)
  let tail := 1 + zsum W (B+1)
  Form.named (fun z s => evalD (B.val z s) (m.val z s)) (geom + table + tail)

private def align (j : Form v) : Form v := 1 + wordRounds (2*j) * choose

private def weights (B j : Form v) : Form v :=
  let W := B + 2*j + B + 1
  Form.named (fun z s => Mantissa.weightsD (B.val z s) (j.val z s))
    (align j + (1 + add (wordRounds W) + divide W))

private def advance (m B j : Form v) : Form v :=
  let W := B*3 + B*B*m + 1
  let quot := times (wordRounds (2 * B.greatest W)) + divide (B+W+1)
  let exp := 3 + add (wordRounds (wordRounds (2*(j+1))))
  let lanes := (Form.const Mantissa.updateMantD).greatest exp
  Form.named (fun z s => Mantissa.advanceD (m.val z s) (B.val z s) (j.val z s))
    (1 + (quot + lanes))

private theorem bank_eq (m B d h : Nat) :
    1 + total (Mantissa.roundD m B d) h = Mantissa.bankD m B d h := by
  unfold Mantissa.bankD
  induction h with
  | zero => rfl
  | succ h ih => rw [total, ← Nat.add_assoc, ih, Mantissa.accumulate]

private def bank (m B h : Form v) : Form v :=
  let pick := choose + zsum B m
  let d := pick + pick + series B m
  let body := weights B.wk .index + d.wk + advance m.wk B.wk .index
  Form.named (fun z s => Mantissa.bankD (m.val z s) (B.val z s)
      (Dynamic.extraD (m.val z s) (B.val z s)) (h.val z s))
    (1 + h.sum body) (by
      intro z s
      exact bank_eq (m.val z s) (B.val z s) (d.val z s) (h.val z s))

private def finish (n cap : Form v) : Form v :=
  let M := 11*n
  let h := 4096 * Sizes.blocks cap
  let B := 40 * ((8+M+h-1).log + 1)
  let test := align h + sub (wordRounds (B + 2*h))
  Form.named (fun z s => Encoded.finishD (n.val z s) (cap.val z s))
    (bank M B h + test + ((Sizes.mux M).h + 1))

private def bound (w n m cap : Expr v) : Form v :=
  let N := Form.ofExpr n
  latency w n m + finish N (N.least (.ofExpr cap))

/-- The encoded graph's depth budget, computed from its shape alone. -/
def formula (w n m cap : Expr v) : Expr v := (bound w n m cap).term

theorem eval_formula (w n m cap : Expr v) (z : Nat) (s : Registers.Bank v) :
    (formula w n m cap).eval z s =
      Encoded.depthBound (w.eval z s) (n.eval z s) (m.eval z s) (cap.eval z s) :=
  (bound w n m cap).spec z s

#print axioms formula
#print axioms eval_formula

end CCV.LayerCursor.Depth
