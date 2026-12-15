import CCV.Registers.Language
import CCV.Generator.ParamArith

namespace CCV.Registers

open CCV.Replay CCV.Generator

abbrev Col (d : Nat) := Fin d → Bool

variable {d e : Nat}

def pack (xs : List (Col d)) : List Bool := xs.flatMap List.ofFn

def cols : Nat → Bank d → List (Col d)
  | 0, _ => []
  | w+1, s => (fun i => decide (s i % 2 = 1)) :: cols w (fun i => s i / 2)

structure Sweep (d e : Nat) where
  emit : Bool → Col d → Bool → Col e
  next : Bool → Col d → Bool → Bool

def Sweep.rows (r : Sweep d e) : Bool → List (Col d) → List Bool → List (Col e)
  | _, [], _ => []
  | c, x :: xs, p => r.emit c x (Param.digit p) :: r.rows (r.next c x (Param.digit p)) xs p.tail

def Sweep.flag (r : Sweep d e) : Bool → List (Col d) → List Bool → Bool
  | c, [], _ => c
  | c, x :: xs, p => r.flag (r.next c x (Param.digit p)) xs p.tail

def Arg.bit (s : Col d) (b : Bool) : Arg d → Bool
  | .zero => false
  | .param => b
  | .reg i => s i

def alu (op : Param.Ripple) (j : Fin d) (x y : Arg d) : Sweep d d where
  emit c s b i := if i = j then op.emit c (x.bit s b) (y.bit s b) else s i
  next c s b := op.next c (x.bit s b) (y.bit s b)

def test (x y : Arg d) : Sweep d d where
  emit _ s _ := s
  next c s b := (Param.subtractor false).next c (x.bit s b) (y.bit s b)

end CCV.Registers
