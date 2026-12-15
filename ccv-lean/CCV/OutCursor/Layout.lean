import CCV.MixedRoots.Shape
import CCV.MixedOut.Base
import CCV.BuildCursor.Core

namespace CCV.OutCursor.Layout
open IndexExpr BuildCursor MixedSchedule MixedOut

private def widthF (P n : Form 1) (k : Nat) : Form 1 :=
  Form.named (fun z s => Readout.work (P.val z s) (n.val z s) k)
    (Form.const (2^k) * (MixedRoots.Shape.width P n + n.rounds + 5))

private def heightF (P n : Form 1) : Level 1 := .ceil (widthF P n 8 + n)

private def stepF (P n : Form 1) (k : Nat) : Form 1 :=
  let H := heightF P n
  let t := Level.ceil n
  let w := widthF P n k
  let u := widthF P n (k+1)
  let prod := 2*w * (1+2*w) + Sizes.tree H H (2*w)
  Form.named (fun z s => stepN (P.val z s) (n.val z s) k)
    (Sizes.add H u + Sizes.sub H u + prod + Sizes.tree H t (w + t.h))

def source (P n : E) := (MixedRoots.Shape.width (.ofExpr P) (.ofExpr n)).term
def gridBit (P n : E) := (MixedRoots.Shape.bits (.ofExpr P) (.ofExpr n)).term
def work (P n : E) (k : Nat) := (widthF (.ofExpr P) (.ofExpr n) k).term
def cap (P n : E) := (heightF (.ofExpr P) (.ofExpr n)).pow
def borrow (P n : E) := (Sizes.borrow (heightF (.ofExpr P) (.ofExpr n))).term

/-- The term for each stride is built at a fixed syntactic level. -/
def stride (P n : E) : Nat → E
  | 0 => work P n 0
  | k+1 => (n+2) * stride P n k + (stepF (.ofExpr P) (.ofExpr n) k).term

def cmp (P n : E) := 2 * stride P n 7 + borrow P n

def port (P n : E) :=
  let s := (((Level.ceil (Form.ofExpr n)).twice.plus (.fixed 8)).slots).term
  (n+1) * (2*cmp P n) + .lit (Sharing.slots 1) + (n+7) * s

variable (z i : Nat) (P n : E)

theorem source_eq : val z i (source P n) = width (val z i P) (val z i n) :=
  (MixedRoots.Shape.width (.ofExpr P) (.ofExpr n)).spec z (arg i)

theorem gridBit_eq : val z i (gridBit P n) = bits (val z i P) (val z i n) :=
  (MixedRoots.Shape.bits (.ofExpr P) (.ofExpr n)).spec z (arg i)

theorem work_eq (k : Nat) : val z i (work P n k) = Readout.work (val z i P) (val z i n) k :=
  (widthF (.ofExpr P) (.ofExpr n) k).spec z (arg i)

theorem cap_eq : val z i (cap P n) = 2^Readout.height (val z i P) (val z i n) :=
  (heightF (.ofExpr P) (.ofExpr n)).spec z (arg i)

theorem borrow_eq : val z i (borrow P n) = Sharing.slots (2*Readout.height (val z i P) (val z i n)+5) :=
  (Sizes.borrow (heightF (.ofExpr P) (.ofExpr n))).spec z (arg i)

theorem stride_eq (k : Nat) : val z i (stride P n k) = wordN (val z i P) (val z i n) k := by
  induction k with
  | zero => exact work_eq z i P n 0
  | succ k ih =>
    exact congr (congrArg Nat.add (congrArg ((val z i n+2) * ·) ih))
      ((stepF (.ofExpr P) (.ofExpr n) k).spec z (arg i))

theorem cmp_eq : val z i (cmp P n) = cmpN (val z i P) (val z i n) := by
  change 2 * val z i (stride P n 7) + val z i (borrow P n) = _
  rw [stride_eq, borrow_eq, Nat.two_mul, Nat.add_assoc]
  rfl

theorem port_eq : val z i (port P n) = checksN (val z i P) (val z i n) + rowN (val z i n) := by
  let s := ((Level.ceil (Form.ofExpr n)).twice.plus (.fixed 8)).slots
  have hs : val z i s.term = Sharing.slots (rowH (val z i n)) := s.spec z (arg i)
  change (val z i n+1) * (2*val z i (cmp P n)) + Sharing.slots 1 +
    (val z i n+7)*val z i s.term = _
  rw [hs, rowN]
  rw [cmp_eq, Nat.succ_mul, Nat.two_mul, Nat.mul_add, checksN]
  omega

#print axioms stride_eq
#print axioms cmp_eq
#print axioms port_eq
end CCV.OutCursor.Layout
