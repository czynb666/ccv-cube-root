import Std

namespace CCV.HistoryVerifier

inductive InputSymbol where
  | left
  | bit (b : Bool)
  | right
  deriving DecidableEq

def readInput (x : List Bool) : Nat → InputSymbol
  | 0 => .left
  | j + 1 => match x[j]? with
    | some b => .bit b
    | none => .right

inductive Move where
  | left
  | stay
  | right

def moveHead (j : Nat) : Move → Nat
  | .left => j - 1
  | .stay => j
  | .right => j + 1

def moveInput (n j : Nat) : Move → Nat
  | .right => if j < n + 1 then j + 1 else j
  | d => moveHead j d

structure Action (states tapes width : Nat) where
  state : Fin states
  inputMove : Move
  workMove : Fin tapes → Move
  write : Fin tapes → Option (Fin width → Bool)

/-- The transition table sees only finite data, never time, addresses or a schedule. -/
structure Machine where
  tapes : Nat
  states : Nat
  width : Nat
  start : Fin states
  blank : Fin width → Bool
  halt : Fin states → Bool
  delta : Fin states → InputSymbol → (Fin tapes → Fin width → Bool) → Action states tapes width

abbrev Symbol (M : Machine) := Fin M.width → Bool
abbrev Instruction (M : Machine) := Action M.states M.tapes M.width

variable {M : Machine}

def transition (M : Machine) (q : Fin M.states) (b : InputSymbol)
    (v : Fin M.tapes → Symbol M) : Instruction M :=
  if M.halt q then ⟨q, .stay, fun _ => .stay, fun _ => none⟩ else M.delta q b v

structure Row (M : Machine) where
  state : Fin M.states
  inputHead : Nat
  workHead : Fin M.tapes → Nat
  write : Fin M.tapes → Option (Symbol M)

/- Independent forward semantics, with the contents of every work cell. -/
structure Config (M : Machine) where
  state : Fin M.states
  inputHead : Nat
  workHead : Fin M.tapes → Nat
  work : Fin M.tapes → Nat → Symbol M

def initial (M : Machine) : Config M :=
  ⟨M.start, 0, fun _ => 0, fun _ _ => M.blank⟩

def action (x : List Bool) (c : Config M) : Instruction M :=
  transition M c.state (readInput x c.inputHead) (fun i => c.work i (c.workHead i))

def step (x : List Bool) (c : Config M) : Config M :=
  let a := action x c
  { state := a.state
    inputHead := moveInput x.length c.inputHead a.inputMove
    workHead := fun i => moveHead (c.workHead i) (a.workMove i)
    work := fun i j =>
      if j = c.workHead i then (a.write i).getD (c.work i j) else c.work i j }

def run (M : Machine) (x : List Bool) : Nat → Config M
  | 0 => initial M
  | t + 1 => step x (run M x t)

/-- A row describes the configuration before its outgoing step. At the clock
boundary there is no outgoing step, even for a nonhalting state. -/
def trueRow (M : Machine) (x : List Bool) (T t : Nat) : Row M :=
  let c := run M x t
  ⟨c.state, c.inputHead, c.workHead, if t < T then (action x c).write else fun _ => none⟩

/- The verifier has access only to a decoded schedule and the read-only input. -/
def writeAt (r : Row M) (i : Fin M.tapes) (j : Nat) : Option (Symbol M) :=
  if j = r.workHead i then r.write i else none

def cell (h : Nat → Row M) : Nat → Fin M.tapes → Nat → Symbol M
  | 0, _, _ => M.blank
  | t + 1, i, j => match writeAt (h t) i j with
    | some b => b
    | none => cell h t i j

def allFin {n : Nat} (p : Fin n → Bool) : Bool := (List.finRange n).all p

def sameSymbol {n : Nat} (u v : Fin n → Bool) : Bool := allFin fun i => u i == v i

def sameWrite {n : Nat} : Option (Fin n → Bool) → Option (Fin n → Bool) → Bool
  | none, none => true
  | some u, some v => sameSymbol u v
  | _, _ => false

def initialCheck (x : List Bool) (h : Nat → Row M) : Bool :=
  let r := h 0
  decide (r.state = M.start) && decide (r.inputHead = 0) &&
    decide (readInput x 0 = .left) && decide (readInput x (x.length + 1) = .right) &&
    allFin fun i => decide (r.workHead i = 0) && sameSymbol (cell h 0 i (r.workHead i)) M.blank

def proposedAction (x : List Bool) (h : Nat → Row M) (t : Nat) : Instruction M :=
  let r := h t
  transition M r.state (readInput x r.inputHead) (fun i => cell h t i (r.workHead i))

def stepCheck (x : List Bool) (h : Nat → Row M) (t : Nat) : Bool :=
  let r := h t
  let s := h (t+1)
  let a := proposedAction x h t
  decide (s.state = a.state) &&
    decide (s.inputHead = moveInput x.length r.inputHead a.inputMove) &&
    allFin fun i => decide (s.workHead i = moveHead (r.workHead i) (a.workMove i)) &&
      sameWrite (r.write i) (a.write i)

def finalCheck (h : Nat → Row M) (T : Nat) : Bool :=
  allFin fun i => (h T).write i |>.isNone

def stepsCheck (x : List Bool) (h : Nat → Row M) (t : Nat) : Nat → Bool
  | 0 => finalCheck h t
  | k + 1 => if stepCheck x h t then stepsCheck x h (t+1) k else false

def check (x : List Bool) (h : Nat → Row M) (T : Nat) : Bool :=
  initialCheck x h && stepsCheck x h 0 T

end CCV.HistoryVerifier
