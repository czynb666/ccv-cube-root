import CCV.Replay.ScanBits
import CCV.Replay.Run

namespace CCV.Replay
namespace Scan

/-- `xs` denotes the unread suffix of the read-only tape, not a work stack.
`back` holds the low bits to restore after propagating a borrow. -/
inductive Cfg where
  | borrow (xs addr back : List Bool)
  | restore (xs addr back : List Bool)
  | clear (b : Bool) (back : List Bool)
  | done (b : Bool)

def start (x addr : List Bool) : Cfg := .borrow x addr []

def stop (b : Bool) : Cfg := .done b

/-- An unfulfilled borrow means that the original address was zero. Only
then read the current symbol and detach from the tape. At EOF the head
stays at EOF and the default symbol is false. -/
def step : Cfg → Option Cfg
  | .borrow xs [] r => some (.clear (xs.head?.getD false) r)
  | .borrow xs (false :: a) r => some (.borrow xs a (true :: r))
  | .borrow xs (true :: a) r => some (.restore xs (false :: a) r)
  | .restore xs a (b :: r) => some (.restore xs (b :: a) r)
  | .restore xs a [] => some (start xs.tail a)
  | .clear b (_ :: r) => some (.clear b r)
  | .clear b [] => some (stop b)
  | .done _ => none

/-- Live cells in both binary work stacks. The answer is in finite control. -/
def cost : Cfg → Nat
  | .borrow _ a r | .restore _ a r => a.length + r.length
  | .clear _ r => r.length
  | .done _ => 0

@[simp] theorem cost_start (x addr : List Bool) : cost (start x addr) = addr.length := rfl

@[simp] theorem cost_stop (b : Bool) : cost (stop b) = 0 := rfl

@[simp] theorem stop_step (b : Bool) : step (stop b) = none := rfl

/-- No step allocates a net cell or discards more than one work cell. -/
theorem step_cost {s t : Cfg} (h : step s = some t) :
    cost t ≤ cost s ∧ cost s ≤ cost t + 1 := by
  cases s with
  | borrow xs a r =>
    cases a with
    | nil => simp [step] at h; subst t; simp [cost]
    | cons b a =>
      cases b <;> simp [step] at h <;> subst t <;> simp [cost, Nat.add_assoc, Nat.add_comm 1]
  | restore xs a r =>
    cases r <;> simp [step] at h <;> subst t <;> simp [cost, start, Nat.add_assoc, Nat.add_comm 1]
  | clear b r =>
    cases r <;> simp [step] at h <;> subst t <;> simp [cost, stop]
  | done => simp [step] at h

/-- Specification only. Offset zero denotes a failed borrow. An offset
`n+1` means a head move is pending and `n` is the already decremented
high part; the bits in `r` still have to be prepended to it. -/
def offset : List Bool → Nat → Nat
  | [], i => i
  | _ :: _, 0 => 0
  | b :: r, n + 1 => offset r (b.toNat + 2 * n + 1)

private theorem offset_even (r : List Bool) (n : Nat) :
    offset r (2 * n) = offset (true :: r) n := by
  cases n with
  | zero => cases r <;> rfl
  | succ n =>
    change offset r (2 * (n + 1)) = offset r (true.toNat + 2 * n + 1)
    exact congrArg (offset r) (by simp; omega)

/-- The requested bit expressed in the current suffix and work stacks. -/
def target : Cfg → Bool
  | .borrow xs a r => xs[offset r (num a)]?.getD false
  | .restore xs a r => xs[offset r (num a + 1)]?.getD false
  | .clear b _ | .done b => b

theorem step_target {s t : Cfg} (h : step s = some t) : target s = target t := by
  cases s with
  | borrow xs a r =>
    cases a with
    | nil =>
      simp [step] at h; subst t
      cases xs <;> cases r <;> rfl
    | cons b a =>
      cases b <;> simp [step] at h <;> subst t
      · simp only [target, num_cons, Bool.toNat_false, Nat.zero_add, offset_even]
      · simp [target, num_cons, Nat.add_comm 1]
  | restore xs a r =>
    cases r with
    | nil =>
      simp [step] at h; subst t
      cases xs <;> simp [target, start, offset]
    | cons => simp [step] at h; subst t; rfl
  | clear b r => cases r <;> simp [step] at h <;> subst t <;> rfl
  | done => simp [step] at h

theorem run_target {budget : Nat} {s t : Cfg} (run : Run step cost budget s t) :
    target s = target t := by
  induction run with
  | refl => rfl
  | cons h _ _ ih => exact (step_target h).trans ih

/-- A successful borrow restores exactly the low bits it pushed. Any
preexisting suffix of the auxiliary stack is left untouched. -/
theorem borrow_pos (xs a r : List Bool) (h : 0 < num a) :
    ∃ d : List Bool, d.length = a.length ∧ num a = num d + 1 ∧
      Run step cost (a.length + r.length) (.borrow xs a r) (.restore xs d r) := by
  induction a generalizing r with
  | nil => simp at h
  | cons b a ih =>
    cases b with
    | true =>
      refine ⟨false :: a, rfl, ?_, .single rfl (Nat.le_refl _) (Nat.le_refl _)⟩
      simp [num, Nat.add_comm]
    | false =>
      have ha : 0 < num a := by simp [num] at h; omega
      obtain ⟨d, len, val, run⟩ := ih (true :: r) ha
      refine ⟨true :: d, by simp [len], ?_, ?_⟩
      · simp [num, val]; omega
      · refine .cons (u := .borrow xs a (true :: r)) rfl (Nat.le_refl _) ?_
        refine (run.mono ?_).trans (.single rfl ?_ ?_)
        · simp only [List.length_cons]; omega
        · simp only [cost, List.length_cons, len]; omega
        · simp [cost, len]

/-- A successful decrement moves the read-only head once, never before
the whole new address has been restored in low-bit-first order. -/
theorem decrement (xs a : List Bool) (h : 0 < num a) :
    ∃ d : List Bool, d.length = a.length ∧ num a = num d + 1 ∧
      Run step cost a.length (start xs a) (start xs.tail d) := by
  obtain ⟨d, len, val, run⟩ := borrow_pos xs a [] h
  refine ⟨d, len, val, run.trans (.single rfl ?_ ?_)⟩
  · simp [cost, len]
  · simp [len]

theorem clear_run (b : Bool) (r : List Bool) :
    Run step cost r.length (.clear b r) (stop b) := by
  induction r with
  | nil => exact .single rfl (Nat.le_refl _) (Nat.le_refl _)
  | cons _ r ih => exact .cons rfl (Nat.le_refl _) (ih.mono (Nat.le_succ _))

/-- For zero, propagation reaches the empty address stack without moving
the head; clearing then removes one pending low bit per transition. -/
theorem borrow_zero (xs a r : List Bool) (h : num a = 0) :
    Run step cost (a.length + r.length) (.borrow xs a r) (stop (xs.head?.getD false)) := by
  induction a generalizing r with
  | nil => exact .cons rfl (Nat.le_refl _) ((clear_run _ r).mono (by simp))
  | cons b a ih =>
    cases b with
    | true => simp [num] at h
    | false =>
      have ha : num a = 0 := by simp [num] at h; omega
      exact .cons rfl (Nat.le_refl _) ((ih (true :: r) ha).mono (by
        simp only [List.length_cons]; omega))

theorem terminates (x addr : List Bool) :
    ∃ b, Run step cost addr.length (start x addr) (stop b) := by
  generalize h : num addr = n
  induction n generalizing x addr with
  | zero => exact ⟨_, borrow_zero x addr [] h⟩
  | succ n ih =>
    obtain ⟨d, len, val, run⟩ := decrement x addr (by omega)
    obtain ⟨b, tail⟩ := ih x.tail d (by omega)
    exact ⟨b, run.trans (tail.mono (Nat.le_of_eq len))⟩

/-- Includes the empty address and out-of-range queries (zero extension). -/
theorem correct_total (x addr : List Bool) :
    Run step cost addr.length (start x addr) (stop (x[num addr]?.getD false)) := by
  obtain ⟨b, run⟩ := terminates x addr
  have h : x[num addr]?.getD false = b := run_target run
  rwa [h]

theorem correct (x addr : List Bool) (h : num addr < x.length) :
    Run step cost addr.length (start x addr) (stop (x[num addr]?.getD false)) := by
  simpa [h] using correct_total x addr

/-- The result is forced and the initial address attains the bound. -/
theorem peak_iff (x addr : List Bool) (b : Bool) (budget : Nat) :
    Run step cost budget (start x addr) (stop b) ↔
      b = x[num addr]?.getD false ∧ addr.length ≤ budget := by
  constructor
  · intro run
    exact ⟨(run_target run).symm, run.start_le⟩
  · rintro ⟨rfl, bound⟩
    exact (correct_total x addr).mono bound

/-- The actual maximum over every execution prefix is the initial cost. -/
theorem peak_eq (s : Cfg) (n : Nat) : Run.peak step cost s n = cost s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases h : step s with
    | none => simp [Run.peak, h]
    | some t => simp [Run.peak, h, ih, Nat.max_eq_left (step_cost h).1]

theorem execute (x addr : List Bool) :
    ∃ n, Run.iter step (start x addr) n = some (stop (x[num addr]?.getD false)) ∧
      Run.peak step cost (start x addr) n = addr.length := by
  obtain ⟨n, hn, _⟩ := (correct_total x addr).to_iter
  exact ⟨n, hn, peak_eq _ n⟩

#print axioms step_cost
#print axioms step_target
#print axioms decrement
#print axioms correct_total
#print axioms correct
#print axioms peak_iff
#print axioms peak_eq
#print axioms execute

end Scan
end CCV.Replay
