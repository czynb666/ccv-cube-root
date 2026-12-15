import CCV.MixedSchedule.BootExpr
import CCV.MixedSchedule.Route
import CCV.Sharing.Signed

namespace CCV.MixedBoot

open Sharing Words MixedSchedule

/-- One spare magnitude position for the non-strict estimate, then a sign bit. -/
def shortWidth (P N : Nat) := 4 * ell P N + 13

variable {a P : Nat} (hn : 3 ≤ a+1)

def num (m : Nat) (i : Fin (pad P)) (c : Fin (a+1)) : Word := fun j =>
  Boot.field hn m i fun v =>
    (BitVec.ofInt (shortWidth P (a+1)) (Boot.raw v c).num).getLsbD j

def quant (s w p : Nat) (x y : Word) : Word :=
  Bits.gridTwos w (signPad s x) (Wire.low s y) (Wire.unitAt p)

def formula (m : Nat) (i : Fin (pad P)) (c : Fin (a+1)) : Word :=
  quant (shortWidth P (a+1)) (width P (a+1)) (bits P (a+1))
    (num hn m i c) (Boot.denominator hn m i c)

/-- Both extensions and the scale use aliases. No wide integer literal table. -/
def backB (s w p : Nat) (x y : Bus) : Build Bus :=
  seqB (treeLitB false) fun z =>
  seqB (treeLitB true) fun t =>
  gridTwosB w (signWire s z x) (fun j => if j < s then y j else z)
    (fun j => if j = p then t else z)

def backN (w : Nat) := 1 + (1 + gridTwosN w)

def laneB (s w p h : Nat) (src : Bus) (x y : Word) : Build Bus :=
  seqB (patches s h x src) fun u =>
  seqB (patches s h y src) (backB s w p u)

def laneN (s w h : Nat) := s*slots h + (s*slots h + backN w)
def laneD (w h : Nat) := h+1+gridTwosD w

def stride (m P N : Nat) := laneN (shortWidth P N) (width P N) (Boot.fieldDepth m P N)
def cost (m P N : Nat) := if P = 0 then 1 else coords P N * stride m P N
def delay (m P N : Nat) := if P = 0 then 0 else laneD (width P N) (Boot.fieldDepth m P N)

def part (P a k : Nat) : Fin (pad P) × Fin (a+1) :=
  if h : k < coords P (a+1) then MixedSchedule.splitAt ⟨k,h⟩ else (⟨0,Nat.le_max_left _ _⟩,0)

def coordB (m P : Nat) (src : Bus) (k : Nat) : Build Bus :=
  let q := part P a k
  laneB (shortWidth P (a+1)) (width P (a+1)) (bits P (a+1)) (Boot.fieldDepth m P (a+1))
    src (num hn m q.1 q.2) (Boot.denominator hn m q.1 q.2)

def arrayB (m P : Nat) (src : Bus) : Build (Nat → Bus) :=
  parB (coords P (a+1)) (stride m P (a+1)) (coordB hn m P src)

/-- `P = 0` has no records to pay for `N`: all pins alias a single zero gate. -/
def bankB (m P : Nat) (src : Bus) : Build Bus :=
  if P = 0 then seqB (treeLitB false) fun z => pureB (fun _ => z)
  else seqB (arrayB hn m P src) fun r =>
    pureB (fun k => r (k / width P (a+1)) (k % width P (a+1)))

end CCV.MixedBoot
