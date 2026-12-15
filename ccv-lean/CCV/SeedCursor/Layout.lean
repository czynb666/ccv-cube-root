import CCV.MixedRoots.Front
import CCV.BuildCursor.Core

namespace CCV.SeedCursor.Layout
open BuildCursor IndexExpr MixedRoots

variable (m P k : E) (z i : Nat)

def cut : E := (Front.inputs (.ofExpr m) (.ofExpr P) (.ofExpr (k+1))).term
def count : E := (Shape.coords (.ofExpr P) (.ofExpr (k+1))).term
def wide : E := (Shape.width (.ofExpr P) (.ofExpr (k+1))).term
def scaleBit : E := (Shape.bits (.ofExpr P) (.ofExpr (k+1))).term
def short : E := (4 * Shape.ell (.ofExpr P) (.ofExpr (k+1)) + 13).term
def size : E := (Front.boot (.ofExpr m) (.ofExpr P) (.ofExpr (k+1))).term

private def times32 (H : Level 1) : Level 1 :=
  ⟨32 * H.h, H.pow.powC 32, by
    intro z x
    change (H.pow.powC 32).eval z x = 2 ^ (32 * H.h.val z x)
    rw [Expr.eval_powC, H.spec, Nat.mul_comm 32, Nat.pow_mul]⟩

def depth : Level 1 :=
  let b := Level.bits (15 + Form.ofExpr m + 2 * Form.ofExpr P + Form.ofExpr (k+1))
  (((times32 b).plus (.fixed 96)).plus (.fixed 8)).plus b

def cells : E := (depth m P k).slots.term

theorem cut_eq : val z i (cut m P k) = MixedInput.inputs (val z i m) (val z i P) (val z i k+1) :=
  Front.eval_inputs (.ofExpr m) (.ofExpr P) (.ofExpr (k+1)) z (arg i)

theorem count_eq : val z i (count P k) = MixedSchedule.coords (val z i P) (val z i k+1) :=
  (Shape.coords (.ofExpr P) (.ofExpr (k+1))).spec z (arg i)

theorem wide_eq : val z i (wide P k) = MixedSchedule.width (val z i P) (val z i k+1) :=
  (Shape.width (.ofExpr P) (.ofExpr (k+1))).spec z (arg i)

theorem scaleBit_eq : val z i (scaleBit P k) = MixedSchedule.bits (val z i P) (val z i k+1) :=
  (Shape.bits (.ofExpr P) (.ofExpr (k+1))).spec z (arg i)

theorem short_eq : val z i (short P k) = MixedBoot.shortWidth (val z i P) (val z i k+1) :=
  (4 * Shape.ell (.ofExpr P) (.ofExpr (k+1)) + 13).spec z (arg i)

theorem size_eq : val z i (size m P k) = MixedBoot.cost (val z i m) (val z i P) (val z i k+1) :=
  Front.eval_boot (.ofExpr m) (.ofExpr P) (.ofExpr (k+1)) z (arg i)

theorem cells_eq : val z i (cells m P k) = Sharing.slots
    (MixedSchedule.Boot.fieldDepth (val z i m) (val z i P) (val z i k+1)) :=
  (depth m P k).slots.spec z (arg i)

def row (t : E) : E := .iteLt t (count P k) (t/(k+1)) 0
def column (t : E) : E := .iteLt t (count P k) (t%(k+1)) 0

theorem part_eq (t : E) :
    val z i (row P k t) = (MixedBoot.part (val z i P) (val z i k) (val z i t)).1.val ∧
    val z i (column P k t) = (MixedBoot.part (val z i P) (val z i k) (val z i t)).2.val := by
  change (if val z i t < val z i (count P k) then val z i t / (val z i k+1) else 0) = _ ∧
    (if val z i t < val z i (count P k) then val z i t % (val z i k+1) else 0) = _
  rw [count_eq, MixedBoot.part]
  split <;> exact ⟨rfl, rfl⟩

#print axioms cells_eq
#print axioms part_eq

end CCV.SeedCursor.Layout
