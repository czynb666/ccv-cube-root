import CCV.IndexExpr.Formula
import CCV.SeriesDag.Laws
import CCV.Sharing.DivDefs

namespace CCV.IndexExpr.Sizes
open Form
variable {v : Nat}

/-- All the one-gate-per-bit operations have the same footprint. -/
def wires (w : Form v) : Form v := named (fun z s => Sharing.lowN (w.val z s)) (w * 1)

def choose (w : Form v) : Form v := named (fun z s => Sharing.chooseN (w.val z s)) (w * 15)

def carry (H : Level v) : Form v := (H.twice.plus (.fixed 4)).slots
def borrow (H : Level v) : Form v := (H.twice.plus (.fixed 5)).slots

def add (H : Level v) (w : Form v) : Form v :=
  named (fun z s => Sharing.addN (H.h.val z s) (w.val z s)) (w * carry H)

def sub (H : Level v) (w : Form v) : Form v :=
  named (fun z s => Sharing.subN (H.h.val z s) (w.val z s)) (w * borrow H)

def tree (H t : Level v) (w : Form v) : Form v :=
  named (fun z s => Sharing.sumTreeN (H.h.val z s) (t.h.val z s) (w.val z s))
    (1 + (t.span - 1) * add H w)

def times (H : Level v) (w : Form v) : Form v :=
  named (fun z s => Sharing.timesN (H.h.val z s) (w.val z s))
    (w * (1+w) + tree H H (2*w))

def zsum (W m : Form v) : Form v :=
  named (fun z s => SeriesDag.zsumN (W.val z s) (m.val z s)) (tree (.ceil W) (.ceil m) W)

def zdot (W m : Form v) : Form v :=
  let t := Level.ceil m
  let H := Level.ceil (2*W + t.h)
  let product := (2*W)*(1+2*W) + tree H H (2*W)
  named (fun z s => SeriesDag.zdotN (W.val z s) (m.val z s))
    (m * product + tree H t (2*W+t.h))

/-- The division circuitry has a different convention for rounds from
    the series circuitry. In particular `bits 1` is one, `ceil 1` is zero. -/
def fixedDiv (H : Level v) (t k : Form v) : Form v :=
  let mul := times H t
  let unit := wires t
  let step := mul + (unit + (add H t + mul))
  let ladder := unit + k * step
  let approx := unit + (sub H t + (ladder + (mul + unit)))
  let repair := (unit + add H t) + (mul + (carry H + choose t))
  named (fun z s => Sharing.fixedN (H.h.val z s) (t.val z s) (k.val z s)) (approx + repair)

def divide (W : Form v) : Form v :=
  let k := Level.bits W
  let H := k.twice.plus (.fixed 4)
  let t := W * (2*W) + W + 2
  let lead := W * wires t + (W * carry H + wires 1)
  let branch := 7 + (choose t + fixedDiv H t k.h)
  let pick := (k.span-1) * choose t
  let quotient := lead + (W * branch + pick)
  named (fun z s => Sharing.divideN (W.val z s)) (wires t + (wires t + quotient))

theorem eval_zdot (W m : Form v) (z : Nat) (s : Registers.Bank v) :
    (zdot W m).term.eval z s = SeriesDag.zdotN (W.val z s) (m.val z s) := (zdot W m).spec z s

theorem eval_divide (W : Form v) (z : Nat) (s : Registers.Bank v) :
    (divide W).term.eval z s = Sharing.divideN (W.val z s) := (divide W).spec z s

#print axioms eval_zdot
#print axioms eval_divide

end CCV.IndexExpr.Sizes
