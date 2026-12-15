import CCV.Replay.GenCore
import CCV.Replay.Scan

namespace CCV.Replay

/-- A left descent needs just the operator. A right descent also remembers
    the already evaluated left bit. Neither stores a gate number. -/
inductive Frame where
  | left (op : Op)
  | right (op : Op) (a : Bool)
  deriving DecidableEq, Repr

def Frame.dir : Frame → Bool
  | .left _ => false
  | .right _ _ => true

def Op.bits : Op → Bool × Bool
  | .and => (false, false)
  | .or => (false, true)
  | .xor => (true, false)
  | .nand => (true, true)

def Frame.bits : Frame → (Bool × Bool) × Bool × Bool
  | .left op => (op.bits, false, false)
  | .right op a => (op.bits, true, a)

theorem Frame.bits_inj {f f' : Frame} (h : f.bits = f'.bits) : f = f' := by
  have op_inj : ∀ {o o' : Op}, o.bits = o'.bits → o = o' := by
    intro o o'
    cases o <;> cases o' <;> simp [Op.bits]
  cases f <;> cases f' <;> simp [bits] at h ⊢
  · exact op_inj h
  · exact ⟨op_inj h.1, h.2⟩

/-- The only varying range in the finite control is that of the fixed
    generator's program counter. -/
inductive PC (g : Gen) where
  | flip
  | spill
  | copy
  | query
  | generate (q : Option Bool) (pc : Fin g.states)
  | reply (t : Tag)
  | borrow
  | restore
  | clear (b : Bool)
  | back (b : Bool)

/-- One single-cell edit, applied at the current stack top. -/
inductive Edit (α : Type) where
  | keep
  | pop
  | push (x : α)
  | replace (x : α)

def Edit.act {α : Type} (e : Edit α) (s : List α) : List α :=
  match e with
  | .keep => s
  | .pop => s.tail
  | .push x => x :: s
  | .replace x => x :: s.tail

def Gen.Edit.lower : Gen.Edit → CCV.Replay.Edit Bool
  | .keep => .keep
  | .pop => .pop
  | .push b => .push b

/-- Read-only heads are resettable, move only forward and are used one at a
    time. `close` detaches the head; it does not erase any work tape. -/
inductive Read where
  | hold | next | params | data | close

def Gen.Move.lower : Gen.Move → Read
  | .stay => .hold
  | .next => .next
  | .rewind => .params

def Read.act (m : Read) (p x rest : List Bool) : List Bool :=
  match m with
  | .hold => rest
  | .next => rest.tail
  | .params => p
  | .data => x
  | .close => []

structure Instr (g : Gen) where
  pc : PC g
  root : Edit Bool := .keep
  a : Edit Bool := .keep
  b : Edit Bool := .keep
  past : Edit Frame := .keep
  todo : Edit Frame := .keep
  read : Read := .hold

/-- Transition table. The only access to size and data is through `symbol`.
    No counter, depth, address width, DAG, or external clock is consulted. -/
def dispatch (g : Gen) (pc : PC g) (root a b : Option Bool)
    (past todo : Option Frame) (symbol : Option Bool) : Option (Instr g) :=
  match pc with
  | .flip =>
    match past with
    | some f => some { pc := .flip, past := .pop, todo := .push f }
    | none => some { pc := .spill }
  | .spill =>
    match root with
    | some v => some { pc := .spill, root := .pop, b := .push v }
    | none => some { pc := .copy }
  | .copy =>
    match b with
    | some v => some { pc := .copy, b := .pop, root := .push v, a := .push v }
    | none => some { pc := .query }
  | .query => some { pc := .generate (todo.map Frame.dir) g.first, read := .params }
  | .generate q k =>
    match g.table k q symbol a b with
    | .go k' m u v => some { pc := .generate q k', a := u.lower, b := v.lower, read := m.lower }
    | .finish t =>
      match b with
      | some _ => some { pc := .generate q k }
      | none => some { pc := .reply t, read := .close }
  | .reply t =>
    match todo with
    | some f => some { pc := .query, todo := .pop, past := .push f }
    | none =>
      match t with
      | .lit v => some { pc := .back v }
      | .inp => some { pc := .borrow, read := .data }
      | .bin op => some { pc := .flip, past := .push (.left op) }
  | .borrow =>
    match a with
    | none => some { pc := .clear (symbol.getD false), read := .close }
    | some false => some { pc := .borrow, a := .pop, b := .push true }
    | some true => some { pc := .restore, a := .replace false }
  | .restore =>
    match b with
    | some v => some { pc := .restore, b := .pop, a := .push v }
    | none => some { pc := .borrow, read := .next }
  | .clear v =>
    match b with
    | some _ => some { pc := .clear v, b := .pop }
    | none => some { pc := .back v }
  | .back v =>
    match past with
    | none => none
    | some (.left op) => some { pc := .flip, past := .replace (.right op v) }
    | some (.right op u) => some { pc := .back (op.eval u v), past := .pop }

/-- Five work stacks. `rest` denotes the unread suffix at the currently
    attached read-only head, not an additional writable list. -/
structure State (g : Gen) where
  pc : PC g
  root : List Bool
  a : List Bool
  b : List Bool
  past : List Frame
  todo : List Frame
  rest : List Bool

variable {g : Gen}

def fire (p x : List Bool) (s : State g) (i : Instr g) : State g :=
  ⟨i.pc, i.root.act s.root, i.a.act s.a, i.b.act s.b,
   i.past.act s.past, i.todo.act s.todo, i.read.act p x s.rest⟩

def step (p x : List Bool) (s : State g) : Option (State g) :=
  (dispatch g s.pc s.root.head? s.a.head? s.b.head? s.past.head? s.todo.head?
    s.rest.head?).map (fire p x s)

/-- Actual live work bits, using the four-bit encoding above. -/
def cost (s : State g) : Nat :=
  s.root.length + s.a.length + s.b.length + 4 * (s.past.length + s.todo.length)

def enter (root : List Bool) (path : List Frame) : State g :=
  ⟨.flip, root, [], [], path, [], []⟩

def leave (root : List Bool) (path : List Frame) (v : Bool) : State g :=
  ⟨.back v, root, [], [], path, [], []⟩

def initial (g : Gen) (root : List Bool) : State g := enter root []

def final (g : Gen) (root : List Bool) (v : Bool) : State g := leave root [] v

@[simp] theorem final_step (p x root : List Bool) (v : Bool) :
    step p x (final g root v) = none := rfl

abbrev Segment (p x : List Bool) (budget : Nat) (s t : State g) : Prop :=
  Run (step p x) cost budget s t

#print axioms Frame.bits_inj
#print axioms final_step

end CCV.Replay
