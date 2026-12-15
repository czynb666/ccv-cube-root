import CCV.HistoryVerifier.ClockInvariant

namespace CCV.HistoryVerifier.Clock
open CCV.Replay

inductive Stack where
  | main | aux | room | timer | low

variable {g : Gen} {params addr : List Bool} {U W : Nat} {s : State g}

private def marks (xs : List Unit) := xs.map fun _ => false

private def pack (a b : List Bool) (r : List Unit) (x : List Bool) (y : List Unit) :
    Stack → List Bool
  | .main => a
  | .aux => b
  | .room => marks r
  | .timer => x
  | .low => marks y

private def simStacks (c : g.Cfg) (r : List Unit) (x : List Bool) (y : List Unit) :
    Stack → List Bool :=
  match c with
  | .active _ _ _ _ a b => pack a b r x y
  | .stopped _ a => pack a [] r x y

/-- The initial allowance occupies the auxiliary tape; the parameter-length
    counter occupies the main tape. Both are drained before address loading.
    Low digits in flight use one marker each, in either carry direction. -/
def contents : State g → Stack → List Bool
  | .tally _ _ _ r x => pack x (marks r) [] [] []
  | .carry _ _ _ r x y | .reset _ _ _ r x y => pack x (marks r) [] [] y
  | .seed _ _ l r x y => pack x (marks l) r y []
  | .feed _ _ rev r x => pack [] rev r x []
  | .load _ rev a r x => pack a rev r x []
  | .test c r x => simStacks c r x []
  | .borrow c r x y | .put c r x y => simStacks c r x y
  | .done _ => fun _ => []

def Stack.height (k : Stack) (s : State g) := (contents s k).length

private def sum (f : Stack → Nat) := f .main + f .aux + f .room + f .timer + f .low

theorem cost_eq (s : State g) : cost g s =
    Stack.main.height s + Stack.aux.height s + Stack.room.height s + Stack.timer.height s +
      Stack.low.height s := by
  cases s
  case' test c _ _ => cases c
  case' borrow c _ _ _ => cases c
  case' put c _ _ _ => cases c
  all_goals simp [cost, Stack.height, contents, simStacks, pack, marks, Gen.cost] <;> omega

theorem Stack.charged (k : Stack) (s : State g) : k.height s ≤ cost g s := by
  rw [cost_eq]
  cases k <;> omega

theorem Invariant.timer_le (h : Invariant params addr U s) (hb : cost g s ≤ U + W) :
    Stack.timer.height s ≤ W := by
  cases s with
  | test c r x | borrow c r x _ | put c r x _ =>
    have he := h.2
    cases c <;> simp only [Stack.height, contents, simStacks, pack, cost] at hb ⊢ <;> omega
  | _ => simp [Stack.height, contents, pack, Invariant, cost] at h hb ⊢ <;> omega

def Stack.cells (k : Stack) (s : State g) (n : Nat) := Run.peak (step g) k.height s n + 1

/-- Count a cell if it was used at any time, including the bottom marker. -/
theorem Stack.used (k : Stack) (s : State g) (n j : Nat) : j < k.cells s n ↔
    ∃ i, i ≤ n ∧ ∃ t, Run.iter (step g) s i = some t ∧ j ≤ k.height t := by
  rw [cells, Nat.lt_succ_iff]
  constructor
  · intro h
    obtain ⟨i, hi, t, ht, he⟩ := Run.peak_attained (step g) k.height s n
    exact ⟨i, hi, t, ht, he.symm ▸ h⟩
  · rintro ⟨i, hi, t, ht, hj⟩
    exact Nat.le_trans hj (Run.le_peak hi ht)

theorem Stack.cells_le (k : Stack) (s : State g) (n : Nat) :
    k.cells s n ≤ Run.peak (step g) (cost g) s n + 1 := by
  obtain ⟨i, hi, t, ht, he⟩ := Run.peak_attained (step g) k.height s n
  rw [cells, ← he]
  exact Nat.succ_le_succ (Nat.le_trans (k.charged t) (Run.le_peak hi ht))

/-- Two bits per cell encode blank, bottom, false and true (`Replay.bitCell`).
    Historical maxima on separate tapes need not be attained simultaneously. -/
def workBits (s : State g) (n : Nat) : Nat := 2 * sum (fun k => k.cells s n)

theorem workBits_le (s : State g) (n : Nat) :
    workBits s n ≤ 10 * Run.peak (step g) (cost g) s n + 10 := by
  have ha := Stack.main.cells_le s n
  have hb := Stack.aux.cells_le s n
  have hr := Stack.room.cells_le s n
  have ht := Stack.timer.cells_le s n
  have hl := Stack.low.cells_le s n
  simp only [workBits, sum]
  omega

#print axioms cost_eq
#print axioms Invariant.timer_le
#print axioms Stack.used
#print axioms workBits_le

end CCV.HistoryVerifier.Clock
