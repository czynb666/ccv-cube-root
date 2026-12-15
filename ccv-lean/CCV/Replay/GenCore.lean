import CCV.Replay.Dag
import CCV.Replay.Run
import CCV.Replay.Word

namespace CCV.Replay

/-- All non-address information in a gate record. -/
inductive Tag where
  | lit (b : Bool)
  | inp
  | bin (op : Op)
  deriving DecidableEq, Repr

def Gate.tag : Gate → Tag
  | .lit b => .lit b
  | .inp _ => .inp
  | .bin op _ _ => .bin op

/-- The query bit chooses a predecessor; `none` asks for the tag alone
    at an internal gate. Input gates always return the input address. -/
def Gate.out (gate : Gate) (w : Nat) (q : Option Bool) : List Bool :=
  match gate with
  | .lit _ => []
  | .inp j => word w j
  | .bin _ l r =>
    match q with
    | none => []
    | some b => word w (if b then r else l)

namespace Gen

inductive Move where
  | stay
  | next
  | rewind

def Move.read (m : Move) (params rest : List Bool) : List Bool :=
  match m with
  | .stay => rest
  | .next => rest.tail
  | .rewind => params

inductive Edit where
  | keep
  | pop
  | push (b : Bool)

def Edit.apply (e : Edit) (xs : List Bool) : List Bool :=
  match e with
  | .keep => xs
  | .pop => xs.tail
  | .push b => b :: xs

inductive Action (n : Nat) where
  | go (pc : Fin n) (move : Move) (main aux : Edit)
  | finish (tag : Tag)

end Gen

/-- A finite transition table: state, query, size symbol, main top, auxiliary top.
    In particular the table cannot inspect the DAG, data bits or work budget. -/
structure Gen where
  states : Nat
  first : Fin states
  table : Fin states → Option Bool → Option Bool → Option Bool → Option Bool → Gen.Action states

namespace Gen

inductive Cfg (g : Gen) where
  | active (params rest : List Bool) (q : Option Bool) (pc : Fin g.states)
      (main aux : List Bool)
  | stopped (tag : Tag) (out : List Bool)

def start (g : Gen) (params : List Bool) (q : Option Bool) (addr : List Bool) : g.Cfg :=
  .active params params q g.first addr []

def stop (g : Gen) (tag : Tag) (out : List Bool) : g.Cfg := .stopped tag out

def cost (g : Gen) : g.Cfg → Nat
  | .active _ _ _ _ a b => a.length + b.length
  | .stopped _ out => out.length

/-- The main stack becomes the output. A premature finish with nonempty
    scratch stack loops, so it cannot witness a successful run. -/
def step (g : Gen) : g.Cfg → Option g.Cfg
  | .stopped _ _ => none
  | .active p r q pc a b =>
    match g.table pc q r.head? a.head? b.head? with
    | .go pc' m x y => some (.active p (m.read p r) q pc' (x.apply a) (y.apply b))
    | .finish t =>
      match b with
      | [] => some (g.stop t a)
      | _ :: _ => some (.active p r q pc a b)

@[simp] theorem cost_start (g : Gen) (params : List Bool) (q : Option Bool) (addr : List Bool) :
    g.cost (g.start params q addr) = addr.length := rfl

@[simp] theorem cost_stop (g : Gen) (t : Tag) (out : List Bool) :
    g.cost (g.stop t out) = out.length := rfl

@[simp] theorem stop_step (g : Gen) (t : Tag) (out : List Bool) :
    g.step (g.stop t out) = none := rfl

/-- Correct answers and a bound on every configuration, including both endpoints.
    Address range conditions on the DAG are separate from this protocol. -/
def Realizes (g : Gen) (params : List Bool) (d : Dag) (w space : Nat) : Prop :=
  ∀ i, i < d.size → ∀ q, Run g.step g.cost space (g.start params q (word w i))
    (g.stop (d.gate i).tag ((d.gate i).out w q))

end Gen

end CCV.Replay
