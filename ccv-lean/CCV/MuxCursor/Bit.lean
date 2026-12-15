import CCV.TreeCursor.FoldEq
import CCV.TreeCursor.TwigBit
import CCV.IndexExpr.Rows

namespace CCV.MuxCursor.Bit
open Registers Sharing IndexExpr TreeCursor SeriesDag.Encoded

def check (r t : Nat) : Words.Expr :=
  if r.testBit t then .var (1+t) else .not (.var (1+t))

theorem eqBits_tree {M r : Nat} (hr : r < M) :
    Encoding.eqBits 1 (Series.rounds M) r = Fold.tree true (Series.rounds M) (check r) := by
  rw [Encoding.eqBits, Encoding.eqWordConst,
    ite_eq_left (Nat.lt_of_lt_of_le hr (Series.rounds_cover M))]
  with_unfolding_all rfl

theorem digit_testBit (r t : Nat) : Encoding.Extra.digit r t = r.testBit t := by
  induction t generalizing r with
  | zero =>
    rw [Encoding.Extra.digit, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one]
  | succ t ih =>
    rw [Encoding.Extra.digit, ih, Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 2 (2^t)]

variable {v : Nat}

/-- A negative test has two separately padded copies of the same variable. -/
def code (r t pin : Expr v) : Twig.Code v :=
  let a := Twig.leaf (.bin .and pin pin)
  fun cells base j => .branch (Twig.digit r t) 1
    (Twig.fork .nand a a cells base j) (a cells base j)

theorem tracks_code (r t pin : Expr v) {z : Nat} {x : Bank v} {src : Bus}
    (hp : pin.eval z x = src (1 + t.eval z x)) :
    Twig.Tracks z x src (check (r.eval z x) (t.eval z x)) (code r t pin) := by
  let a := Twig.leaf (.bin .and pin pin)
  have hv : Twig.Tracks z x src (.var (1 + t.eval z x)) a := by
    apply Twig.Tracks.leaf
    simp only [Cursor.view, GateExpr.eval, hp]
  have hn : Twig.Tracks z x src (.not (.var (1 + t.eval z x))) (Twig.fork .nand a a) :=
    Twig.Tracks.fork rfl hv hv
  intro cells base j h hc
  rw [code, GateExpr.eval, Twig.eval_digit, digit_testBit, check]
  cases (r.eval z x).testBit (t.eval z x)
  · exact hn cells base j hc
  · exact hv cells base j hc

def port (w n m p r t : Expr v) : Twig.Code v := code r t (Rows.portBus w n m p (1+t))

theorem eval_pin (w n m p t : Expr v) (z : Nat) (x : Bank v) (data : Bus)
    (ht : t.eval z x < Series.rounds (11*n.eval z x)) :
    (Rows.portBus w n m p (1+t)).eval z x = muxWire (11*n.eval z x)
      (RowLayout.portBus (n.eval z x) (RowLayout.terminal (w.eval z x) (n.eval z x) (m.eval z x))
        (p.eval z x)) data (1 + t.eval z x) := by
  rw [Rows.eval_portBus, muxWire, ite_eq_left (Nat.add_lt_add_left ht 1)]
  rfl

theorem pin_safe (w n m p t : Expr v) (z : Nat) (x : Bank v) (cap : Nat)
    (hp : p.eval z x < 2*n.eval z x) (ht : t.eval z x < Series.rounds (11*n.eval z x)) :
    let C := RowLayout.circuit (w.eval z x) (n.eval z x) (m.eval z x) cap
    let i := (Rows.portBus w n m p (1+t)).eval z x
    i < C.size ∧ C.depth i ≤ RowLayout.latency (w.eval z x) (n.eval z x) (m.eval z x) := by
  rw [Rows.eval_portBus]
  exact RowLayout.port_bus (w.eval z x) (m.eval z x) cap hp (1 + t.eval z x)
    (Nat.add_lt_add_left ht 1)

theorem tracks_port (w n m p r t : Expr v) (z : Nat) (x : Bank v) (data : Bus)
    (ht : t.eval z x < Series.rounds (11*n.eval z x)) :
    Twig.Tracks z x (muxWire (11*n.eval z x)
      (RowLayout.portBus (n.eval z x) (RowLayout.terminal (w.eval z x) (n.eval z x) (m.eval z x))
        (p.eval z x)) data) (check (r.eval z x) (t.eval z x)) (port w n m p r t) :=
  tracks_code r t _ (eval_pin w n m p t z x data ht)

#print axioms eqBits_tree
#print axioms digit_testBit
#print axioms tracks_code
#print axioms eval_pin
#print axioms pin_safe
#print axioms tracks_port

end CCV.MuxCursor.Bit
