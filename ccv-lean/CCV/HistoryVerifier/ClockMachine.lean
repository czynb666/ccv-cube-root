import CCV.HistoryVerifier.ClockCover
import CCV.HistoryVerifier.ClockGuard

namespace CCV.HistoryVerifier.Clock
open CCV.Replay

/-- The two source tapes (`p`, `addr`) are read-only. `rest` and `src`
    are head positions, not copies. All other lists are work stacks. -/
inductive State (g : Gen) where
  | tally (p addr rest : List Bool) (room : List Unit) (count : List Bool)
  | carry (p addr rest : List Bool) (room : List Unit) (hi : List Bool) (lo : List Unit)
  | reset (p addr rest : List Bool) (room : List Unit) (hi : List Bool) (lo : List Unit)
  | seed (p addr : List Bool) (left room : List Unit) (count bits : List Bool)
  | feed (p src rev : List Bool) (room : List Unit) (bits : List Bool)
  | load (p rev main : List Bool) (room : List Unit) (bits : List Bool)
  | test (c : g.Cfg) (room : List Unit) (bits : List Bool)
  | borrow (c : g.Cfg) (room : List Unit) (hi : List Bool) (lo : List Unit)
  | put (c : g.Cfg) (room : List Unit) (hi : List Bool) (lo : List Unit)
  | done (out : Option Bool)

/-- The supplied `U` is charged even in unary. No parameter length, deadline
    or advice is supplied. The two initial bits represent the integer two. -/
def initial (g : Gen) (params addr : List Bool) (U : Nat) : State g :=
  .tally params addr params (List.replicate U ()) [false, true]

def final (g : Gen) (out : Option Bool) : State g := .done out

def reply (g : Gen) : g.Cfg → Option Bool
  | .stopped (.lit b) [] => some b
  | _ => none

/-- Generate the clock by counting input symbols, copy at most `U` request
    bits, then test for a halt *before* taking a tick. Only the fixed table
    of `g` and a bounded number of stack tops are inspected in one step. -/
def step (g : Gen) : State g → Option (State g)
  | .tally p addr (_ :: rest) r count => some (.carry p addr rest r count [])
  | .tally p addr [] r count =>
    some (.seed p addr r [] count (List.replicate (sizeBits g.states + 3) true))
  | .carry p addr rest r (true :: hi) lo => some (.carry p addr rest r hi (() :: lo))
  | .carry p addr rest r (false :: hi) lo => some (.reset p addr rest r (true :: hi) lo)
  | .carry p addr rest r [] lo => some (.reset p addr rest r [true] lo)
  | .reset p addr rest r hi (_ :: lo) => some (.reset p addr rest r (false :: hi) lo)
  | .reset p addr rest r hi [] => some (.tally p addr rest r hi)
  | .seed p addr (_ :: left) r count bits =>
    some (.seed p addr left (() :: r) count (true :: true :: bits))
  | .seed p addr [] r (_ :: count) bits => some (.seed p addr [] r count (true :: bits))
  | .seed p addr [] r [] bits => some (.feed p addr [] r bits)
  | .feed p (v :: src) rev (_ :: r) bits => some (.feed p src (v :: rev) r bits)
  | .feed _ (_ :: _) _ [] _ => some (.done none)
  | .feed p [] rev r bits => some (.load p rev [] r bits)
  | .load p (v :: rev) a r bits => some (.load p rev (v :: a) r bits)
  | .load p [] a r bits => some (.test (g.start p none a) r bits)
  | .test c r bits =>
    match c with
    | .stopped _ _ => some (.done (reply g c))
    | .active .. => some (.borrow c r bits [])
  | .borrow _ _ [] _ => some (.done none)
  | .borrow c r (false :: hi) lo => some (.borrow c r hi (() :: lo))
  | .borrow c r (true :: hi) lo => some (.put c r (false :: hi) lo)
  | .put c r hi (_ :: lo) => some (.put c r (true :: hi) lo)
  | .put c r bits [] =>
    match g.step c, adjust g c r with
    | some d, some s => some (.test d s bits)
    | _, _ => some (.done none)
  | .done _ => none

/-- Live work cells, including the slack stack, the reversed request and
    pending carries/borrows. A terminal result is part of finite control. -/
def cost (g : Gen) : State g → Nat
  | .tally _ _ _ r x => r.length + x.length
  | .carry _ _ _ r x y | .reset _ _ _ r x y => r.length + x.length + y.length
  | .seed _ _ l r x y => l.length + r.length + x.length + y.length
  | .feed _ _ a r x => a.length + r.length + x.length
  | .load _ b a r x => a.length + b.length + r.length + x.length
  | .test c r x => g.cost c + r.length + x.length
  | .borrow c r x y | .put c r x y => g.cost c + r.length + x.length + y.length
  | .done _ => 0

def budget (g : Gen) (params : List Bool) (U : Nat) : Nat :=
  U + width g params U + (U + sizeBits params.length + 5)

theorem budget_eq (g : Gen) (params : List Bool) (U : Nat) :
    budget g params U = 4 * U + 2 * sizeBits params.length + sizeBits g.states + 8 := by
  rw [budget, width_eq]; omega

theorem budget_le (g : Gen) (params : List Bool) (U : Nat) :
    budget g params U ≤ (sizeBits g.states + 12) * (U + sizeBits params.length) := by
  have h := Nat.le_mul_of_pos_right (sizeBits g.states + 8)
    (show 0 < U + sizeBits params.length by unfold sizeBits; omega)
  rw [budget_eq, show sizeBits g.states + 12 = sizeBits g.states + 8 + 4 by omega,
    Nat.add_mul]
  omega

@[simp] theorem final_step (g : Gen) (out : Option Bool) : step g (final g out) = none := rfl

@[simp] theorem cost_final (g : Gen) (out : Option Bool) : cost g (final g out) = 0 := rfl

@[simp] theorem cost_initial (g : Gen) (params addr : List Bool) (U : Nat) :
    cost g (initial g params addr U) = U + 2 := by simp [initial, cost]

theorem reply_iff {g : Gen} {c : g.Cfg} {b : Bool} :
    reply g c = some b ↔ c = g.stop (.lit b) [] := by
  cases c with
  | active => simp [reply, Gen.stop]
  | stopped t a => cases t <;> cases a <;> simp [reply, Gen.stop]

#print axioms budget_eq
#print axioms budget_le
#print axioms reply_iff

end CCV.HistoryVerifier.Clock
