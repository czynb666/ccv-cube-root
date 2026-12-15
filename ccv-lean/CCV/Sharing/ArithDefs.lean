import CCV.Sharing.PatchDefs
import CCV.Words.Carry
import CCV.Words.Shift

namespace CCV.Sharing
open Words

/-- Local ports `[0,w)`, `[w,2*w)`, `2*w` refer only to existing gates. -/
def arithSrc (w : Nat) (x y : Bus) (c : Nat) : Bus := fun i =>
  if i < w then x i else if i < w+w then y (i-w) else c

def rhsPorts (w : Nat) : Word := fun i => .var (w+i)

def addN (H w : Nat) := w * slots (2*H+4)
def addD (H : Nat) := 2*H+5
def addB (H w : Nat) (x y : Bus) : Build Bus :=
  patches w (2*H+4) (add H Expr.var (rhsPorts w)) (arithSrc w x y 0)

def subN (H w : Nat) := w * slots (2*H+5)
def subD (H : Nat) := 2*H+6
def subB (H w : Nat) (x y : Bus) : Build Bus :=
  patches w (2*H+5) (sub H Expr.var (rhsPorts w)) (arithSrc w x y 0)

def uleN (H _w : Nat) := slots (2*H+4)
def uleD (H : Nat) := 2*H+5
def uleB (H w : Nat) (x y : Bus) : Build Nat :=
  patch (2*H+4) (ule H w Expr.var (rhsPorts w)) (arithSrc w x y 0)

def chooseN (w : Nat) := w * slots 3
def chooseD := 4
def chooseB (w c : Nat) (x y : Bus) : Build Bus :=
  patches w 3 (Wire.choose (.var (w+w)) Expr.var (rhsPorts w)) (arithSrc w x y c)

def unitN (w : Nat) := w * slots 0
def unitD := 1
def unitB (w j : Nat) : Build Bus := patches w 0 (Wire.unitAt j) (fun _ => 0)

def lowN (w : Nat) := w * slots 0
def lowD := 1
def lowB (w n : Nat) (x : Bus) : Build Bus := patches w 0 (Wire.low n Expr.var) x

def dropN (w : Nat) := w * slots 0
def dropD := 1
def dropB (w k : Nat) (x : Bus) : Build Bus := patches w 0 (Wire.drop w k Expr.var) x

def zeroN (w : Nat) := w * slots 0
def zeroD := 1
def zeroB (w : Nat) : Build Bus := patches w 0 (fun _ => .lit false) (fun _ => 0)

def pushN (w : Nat) := w * slots 0
def pushD := 1
def pushB (w k : Nat) (x : Bus) : Build Bus := patches w 0 (Wire.push k Expr.var) x

@[simp] theorem addB_size (H w : Nat) (x y : Bus) (b : Nat) :
    (addB H w x y b).size = addN H w := rfl

@[simp] theorem subB_size (H w : Nat) (x y : Bus) (b : Nat) :
    (subB H w x y b).size = subN H w := rfl

@[simp] theorem uleB_size (H w : Nat) (x y : Bus) (b : Nat) :
    (uleB H w x y b).size = uleN H w := rfl

@[simp] theorem chooseB_size (w c : Nat) (x y : Bus) (b : Nat) :
    (chooseB w c x y b).size = chooseN w := rfl

@[simp] theorem unitB_size (w j b : Nat) : (unitB w j b).size = unitN w := rfl

@[simp] theorem lowB_size (w n : Nat) (x : Bus) (b : Nat) :
    (lowB w n x b).size = lowN w := rfl

@[simp] theorem dropB_size (w k : Nat) (x : Bus) (b : Nat) :
    (dropB w k x b).size = dropN w := rfl

@[simp] theorem zeroB_size (w b : Nat) : (zeroB w b).size = zeroN w := rfl

@[simp] theorem pushB_size (w k : Nat) (x : Bus) (b : Nat) :
    (pushB w k x b).size = pushN w := rfl

theorem unitN_eq (w : Nat) : unitN w = w := Nat.mul_one w
theorem lowN_eq (w : Nat) : lowN w = w := Nat.mul_one w
theorem dropN_eq (w : Nat) : dropN w = w := Nat.mul_one w
theorem zeroN_eq (w : Nat) : zeroN w = w := Nat.mul_one w
theorem pushN_eq (w : Nat) : pushN w = w := Nat.mul_one w

end CCV.Sharing
