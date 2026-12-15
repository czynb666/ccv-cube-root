import CCV.IndexExpr.Costs
import CCV.SeriesDag.Stages

namespace CCV.IndexExpr.Sizes
open Form SeriesDag
variable {v : Nat}

def width (B m : Form v) : Form v :=
  named (fun z s => Series.width (B.val z s) (m.val z s))
    ((B+3)*B*m + (m.rounds + (2*B+4)) + 2)

def geom (B m : Form v) : Form v :=
  let W := width B m
  let q := choose W
  let row := wires W + (sub (.ceil W) W + m * (q + (q + (q + q))))
  let initial := W + (W + (W + m * row))
  let dot := zdot W m
  let cell := dot + (dot + (wires W + add (.ceil W) W))
  named (fun z s => geomN (B.val z s) (m.val z s)) (initial + m.rounds * (m * (m * cell)))

def table (B m : Form v) : Form v :=
  let W := width B m
  let masked := zdot W B + choose W
  let inv := m * masked + (zsum W m + sub (.ceil W) W)
  let row := inv + (choose W + choose W)
  let rhs := W + (W + (W + m * row))
  named (fun z s => tableN (B.val z s) (m.val z s)) (W + B * (rhs + m * zdot W m))

def seriesCost (B m : Form v) : Form v :=
  let W := width B m
  let tail := m * ((B+1) * wires W + zsum W (B+1))
  named (fun z s => evalN (B.val z s) (m.val z s)) (geom B m + (table B m + tail))

def theta (w B : Form v) : Form v :=
  let W := w+B+1
  let pad := wires W
  named (fun z s => Mantissa.thetaN (w.val z s) (B.val z s))
    (pad + (pad + (pad + (add (.bits W) W + divide W))))

def align (B j : Form v) : Form v :=
  let w := B + 2*j
  named (fun z s => Mantissa.alignN (B.val z s) (j.val z s))
    (wires w + ((2*j).log + 1) * choose w)

def rates (m B j : Form v) : Form v :=
  let pick := m * choose B + zsum B m
  let route := m * pick + pick
  let pairs := m * (m * theta (B + 2*j) B)
  named (fun z s => Dynamic.ratesN (m.val z s) (B.val z s) (j.val z s))
    (m * align B j + (wires B + (pairs + m * route)))

def update (B W j : Form v) : Form v :=
  let w := B.greatest W
  let quot := times (.bits (2*w)) w + divide (B+W+1)
  let mant := choose B + choose B
  let k := (2*(j+1)).log + 1
  let exp := 7 + add (.bits k) k
  named (fun z s => Mantissa.updateN (B.val z s) (W.val z s) (j.val z s))
    (1 + (quot + (mant + exp)))

def advance (m B j : Form v) : Form v :=
  let W := B*3 + B*B*m + 1
  named (fun z s => Mantissa.advanceN (m.val z s) (B.val z s) (j.val z s))
    (wires W + m * update B W j)

def step (m B j : Form v) : Form v :=
  named (fun z s => Dynamic.stepN (m.val z s) (B.val z s) (j.val z s))
    (rates m B j + (seriesCost B m + advance m B j))

def test (m B j : Form v) : Form v :=
  let w := B + 2*j
  named (fun z s => Mantissa.testN (m.val z s) (B.val z s) (j.val z s))
    (m * align B j + (wires w + m * borrow (.bits w)))

private theorem accumulate (a : Nat) (f : Nat → Nat) (k : Nat) :
    a + total f k = Mantissa.accumulate a f k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [total, ← Nat.add_assoc, ih, Mantissa.accumulate]

/-- One statically compiled body. Its iteration count and local widths both
    vary; the lexical shifts keep the original shape visible inside the loop. -/
def iterate (m B h : Form v) : Form v :=
  let start := wires B + (wires 1 + 0)
  named (fun z s => Dynamic.iterateN (m.val z s) (B.val z s) (h.val z s))
    (start + h.sum (step m.wk B.wk .index)) (by
      intro z s
      exact accumulate (Mantissa.startN (B.val z s)) (Dynamic.stepN (m.val z s) (B.val z s))
        (h.val z s))

def bank (m h : Form v) : Form v :=
  let B := 40 * ((8+m+h-1).log + 1)
  named (fun z s => Dynamic.runN (m.val z s) (h.val z s)) (iterate m B h + test m B h)

theorem eval_step (m B j : Form v) (z : Nat) (s : Registers.Bank v) :
    (step m B j).term.eval z s = Dynamic.stepN (m.val z s) (B.val z s) (j.val z s) :=
  (step m B j).spec z s

theorem eval_bank (m h : Form v) (z : Nat) (s : Registers.Bank v) :
    (bank m h).term.eval z s = Dynamic.runN (m.val z s) (h.val z s) := (bank m h).spec z s

#print axioms eval_step
#print axioms eval_bank

end CCV.IndexExpr.Sizes
