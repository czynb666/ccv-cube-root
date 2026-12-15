import CCV.NamedCursor.FrontRegion
import CCV.NamedGraph.Roots
import CCV.MuxCursor.Frame
import CCV.MuxCursor.Select
import CCV.TreeCursor.Straight

namespace CCV.NamedCursor.Front
open Registers Replay Sharing IndexExpr TreeCursor NamedGraph
open CCV.IndexExpr.Shape (dim)
open CCV.MuxCursor (Code)
open CCV.MuxCursor.Plan (closed)

namespace Region

/-- Unroll a fixed number of levels of the actual (possibly uneven) split.
    The empty fold is a literal and so includes its entire padding. -/
def fold (a : Region) : Nat → Nat → Region
  | 0, n => if n < 1 then all else if n < 2 then a else head
  | t+1, n => if n < 1 then all else if n < 2 then a else
      fork (fold a t (n/2)) (fold a t (n-n/2))

def cmp := fork hole (fork hole all)
def ltTest := fork cmp cmp
def same := fork cmp cmp
def active := fork same same
def emit := fork active head
def check := fork head head
def flag (w n : Nat) :=
  fork (fork (fork cmp ltTest) (fork (fold ltTest 1 w) (fold (fork ltTest ltTest) 1 n))) cmp

def lane (m w n p : Nat) :=
  if p < length m w n then fork all (fold emit 1 n)
  else if p < dataLen m w n then all
  else if p < dataLen m w n + 1 then flag w n
  else fold check 1 (bits m w n)

end Region

def band (m w n i : Nat) : Prop :=
  let a := tape m w n
  let c := slots (height m w n)
  let p := (i-a)/c
  i < a ∨ (p < lanes m w n ∧ (Region.lane m w n p).Contains c ((i-a)%c))

set_option linter.unusedVariables false in
/-- Capacity changes formulas inside the counter, not these physical regions. -/
def Known (m w n s : Expr 0) (z i : Nat) : Prop := band (dim m z) (dim w z) (dim n z) i

namespace Piece
variable {v : Nat}

def fold (conj : Bool) (leaf : Expr v → Piece v) : Nat → Expr v → Expr v → Piece v
  | 0, n, off => branch n 1 (lit conj) (branch n 2 (leaf off)
      (fork (if conj then .and else .or) hole hole))
  | t+1, n, off => branch n 1 (lit conj) (branch n 2 (leaf off)
      (fork (if conj then .and else .or) (fold conj leaf t (n/2) off)
        (fold conj leaf t (n-n/2) (off+n/2))))

def cmp : Piece v := fork .or hole (fork .and hole (lit true))
def below : Piece v := neg cmp
def same : Piece v := fork .and cmp cmp
def active : Piece v := neg same
def emit : Piece v := fork .and active (fork .and hole hole)

def check (p off : Expr v) : Piece v :=
  let side := fork .and hole hole
  branch (Twig.digit p off) 1 (neg (fork .or hole hole)) (fork .or side side)

def flag (w n : Expr v) :=
  let wires := fold true (fun _ => below) 1 w 0
  let pairs := fold true (fun _ => fork .and below below) 1 n 0
  fork .and (fork .and (fork .and cmp below) (fork .and wires pairs)) cmp

def source (m w n i k : Expr v) : Piece v :=
  let a := Roots.field m w n
  let u := m + a * (2+i) + (k-3)
  branch i w
    (branch k 3 (full (Twig.bit (Twig.digit 1 k)))
      (branch (k-3) a (copy (Roots.lengthCode m w n) u) (lit false)))
    (lit false)

def stride (m w n : Expr v) : Expr v :=
  let d := Roots.field m w n + 1
  3+d+d

def description (m w n p : Expr v) : Piece v :=
  let d := stride m w n
  fork .or (source m w n (p/d) (p%d)) (fold false (fun _ => emit) 1 n 0)

def lane (m w n p : Expr v) : Piece v :=
  let l := (w+n) * stride m w n
  let a := Roots.inputCount m w n
  branch p l (description m w n p)
    (branch p a (copy (Roots.lengthCode m w n) (p-l))
      (branch p (a+1) (flag w n) (fold true (check (p-(a+1))) 1 (Roots.field m w n + 1) 0)))

end Piece

def owns (m w n : Expr 1) : Expr 1 :=
  let i := Expr.idNo
  let a := Roots.lengthCode m w n
  let c := Roots.depthSlots m w n
  let p := (i-a)/c
  .iteLt i a 1 (.iteLt p (Roots.inputCount m w n + 1 + 2*(w+n))
    ((Piece.lane m w n p).owns c ((i-a)%c)) 0)

def gate (m w n : Expr 1) : GateExpr 1 :=
  let i := Expr.idNo
  let a := Roots.lengthCode m w n
  let c := Roots.depthSlots m w n
  let p := (i-a)/c
  .branch i a (.inp i) ((Piece.lane m w n p).run c (a+p*c) ((i-a)%c))

set_option linter.unusedVariables false in
def program (m w n s : Expr 0) (r : Nat) (rest : Code) : Code :=
  Code.select (owns (closed m) (closed w) (closed n))
    (Code.ofPatch (Patch.straight (gate (closed m) (closed w) (closed n))) r) rest

theorem radius_le (m w n s : Expr 0) (r : Nat) (rest : Code) :
    r ≤ (program m w n s r rest).radius := by
  unfold program
  refine Nat.le_trans ?_ (Code.select_left ..)
  exact Nat.le_max_left ..

end CCV.NamedCursor.Front
