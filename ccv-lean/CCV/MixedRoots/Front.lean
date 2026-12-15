import CCV.MixedRoots.Shape
import CCV.MixedInput.Signals
import CCV.MixedBoot.Base

namespace CCV.MixedRoots.Front
open IndexExpr IndexExpr.Form IndexExpr.Sizes
variable {v : Nat}

def onZero (x a b : Form v) : Form v :=
  ⟨.iteLt x.term 1 a.term b.term, fun z s => if x.val z s = 0 then a.val z s else b.val z s, by
    intro z s
    change (if x.term.eval z s < 1 then a.term.eval z s else b.term.eval z s) = _
    simp only [x.spec, a.spec, b.spec, Nat.lt_one_iff]⟩

/-- Only a fixed multiplier of a height is needed. Its span is a fixed
    power of the original span, not exponentiation by a run-time index. -/
private def scale (k : Nat) (H : Level v) : Level v :=
  ⟨const k * H.h, H.pow.powC k, by
    intro z s
    change (H.pow.powC k).eval z s = 2 ^ (k * H.h.val z s)
    rw [Expr.eval_powC, H.spec, Nat.mul_comm k, Nat.pow_mul]⟩

private def field (m P N : Form v) : Level v := .bits (15 + m + 2*P + N)

def inputs (m P N : Form v) : Form v :=
  named (fun z s => MixedInput.inputs (m.val z s) (P.val z s) (N.val z s))
    (m + (field m P N).h * ((N+5)*P))

private def rounds (m P N : Form v) : Form v := onZero P 0 (field m P N).h

private def pitch (P : Form v) : Form v := 17*P + 5
private def columns (P : Form v) : Form v := (10*P + 5) * pitch P

def patchSlots (m P N : Form v) : Form v :=
  let wide := (scale 64 (field m P N)).plus (.fixed 192)
  named (fun z s => Sharing.slots (MixedInput.height (m.val z s) (P.val z s) (N.val z s)))
    (onZero P 1 (wide.plus (.fixed 1)).slots) (by
      intro z s
      change (if P.val z s = 0 then 1 else
        Sharing.slots (MixedInput.wide (m.val z s) (P.val z s) (N.val z s) + 1)) = _
      rw [MixedInput.height]
      split <;> rfl)

def cost (m P N : Form v) : Form v :=
  named (fun z s => MixedInput.cost (m.val z s) (P.val z s) (N.val z s))
    ((rounds m P N + 2) * (columns P * patchSlots m P N))

def flag (m P N : Form v) : Form v :=
  let k := patchSlots m P N
  let base := inputs m P N + (rounds m P N + 1) * (columns P * k)
  named (fun z s => MixedInput.flag (m.val z s) (P.val z s) (N.val z s))
    (base + ((4*P+2) * pitch P) * k + (k-1))

private def negate (w : Form v) : Form v :=
  named (fun z s => Sharing.negateN (w.val z s))
    (wires w + (sub (.bits w) w + choose w))

private def nearest (W : Form v) : Form v :=
  let H := (Level.bits W).twice.plus (.fixed 4)
  let t := W * (2*W) + W + 2
  let inc := wires t + add H t
  let adjust := times H t + (sub H t + (add H t + (carry H + (inc + choose t))))
  named (fun z s => Sharing.nearestN (W.val z s)) (divide W + adjust)

/-- Signed grid rounding, including the single unpacking gate at width zero. -/
def gridTwos (w : Form v) : Form v :=
  let unpack := onZero w 1 (negate w)
  let grid := times (.bits (2*w)) w + (wires (2*w) + nearest (2*w))
  let pack := wires (2*w+1) + negate (2*w+1)
  named (fun z s => Sharing.gridTwosN (w.val z s)) (unpack + (grid + pack))

private def stride (m P N : Form v) : Form v :=
  let b := field m P N
  let short := (scale 32 b).plus (.fixed 96)
  let depth := (short.plus (.fixed 8)).plus b
  let patches := (4 * Shape.ell P N + 13) * depth.slots
  let back := 1 + (1 + gridTwos (Shape.width P N))
  named (fun z s => MixedBoot.stride (m.val z s) (P.val z s) (N.val z s))
    (patches + (patches + back))

def boot (m P N : Form v) : Form v :=
  named (fun z s => MixedBoot.cost (m.val z s) (P.val z s) (N.val z s))
    (onZero P 1 (Shape.coords P N * stride m P N))

theorem eval_inputs (m P N : Form v) (z : Nat) (s : Registers.Bank v) :
    (inputs m P N).term.eval z s = MixedInput.inputs (m.val z s) (P.val z s) (N.val z s) :=
  (inputs m P N).spec z s

theorem eval_cost (m P N : Form v) (z : Nat) (s : Registers.Bank v) :
    (cost m P N).term.eval z s = MixedInput.cost (m.val z s) (P.val z s) (N.val z s) :=
  (cost m P N).spec z s

theorem eval_flag (m P N : Form v) (z : Nat) (s : Registers.Bank v) :
    (flag m P N).term.eval z s = MixedInput.flag (m.val z s) (P.val z s) (N.val z s) :=
  (flag m P N).spec z s

theorem eval_boot (m P N : Form v) (z : Nat) (s : Registers.Bank v) :
    (boot m P N).term.eval z s = MixedBoot.cost (m.val z s) (P.val z s) (N.val z s) :=
  (boot m P N).spec z s

theorem eval_empty (m N : Form v) (z : Nat) (s : Registers.Bank v) :
    (inputs m 0 N).term.eval z s = m.val z s ∧ (cost m 0 N).term.eval z s = 50 ∧
    (flag m 0 N).term.eval z s = m.val z s + 35 ∧ (boot m 0 N).term.eval z s = 1 := by
  rw [eval_inputs, eval_cost, eval_flag, eval_boot]
  exact ⟨rfl, rfl, rfl, rfl⟩

#print axioms eval_inputs
#print axioms eval_cost
#print axioms eval_flag
#print axioms eval_boot
#print axioms eval_empty

end CCV.MixedRoots.Front
