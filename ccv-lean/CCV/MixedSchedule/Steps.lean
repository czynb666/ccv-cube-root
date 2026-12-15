import CCV.MixedSchedule.Padding
import CCV.MixedSchedule.Serial

namespace CCV.MixedSchedule

open Spin
open Slots.Mix (Node advance iterate scale spent Stage)

variable {m a P j : Nat}

abbrev State (a : Nat) := Nat → Coordinates.Data a
abbrev Tick (P N : Nat) := Nat → List (Node N) → Tape P N → Tape P N
abbrev Step (a : Nat) := Nat → List (Node (a+1)) → State a → State a

def save (P : Nat) (y : State a) := send (snapshot P y)
def load (f : Tape P (a+1)) := receive (takeBank f)

theorem save_load (f : Tape P (a+1)) : save P (load f) = f := by
  rw [save, load, snapshot_receive, send_take]

theorem load_save (P : Nat) (y : State a) : load (save P y) = receive (snapshot P y) := by
  rw [load, save, take_send]

theorem load_word (f : Tape P (a+1)) (i : Fin (pad P)) (c : Fin (a+1)) :
    Words.sval (Encoding.Extra.extend f) (width P (a+1)) (laneWord i c) =
      Series.encode (bits P (a+1)) (component (load f i) c) := by
  have h := lane_sval (takeBank f) i c
  rw [send_take] at h
  rw [h, load, received_int]

def AtStage (hn : 3 ≤ a+1) (P j : Nat) (rs : List (Node (a+1))) (y : State a) : Prop :=
  Stage hn (scale j) rs y (degree P (a+1)) (grid P (a+1))
    (2^(stages P + 2)) (spent a (grid P (a+1)) (stages P) j)

def reference (hn : 3 ≤ a+1) (P : Nat) : Step a := fun j rs y =>
  advance hn (scale j) rs y (degree P (a+1)) (grid P (a+1))

/-- Only the genuine rows are requested from the arithmetic subroutine. -/
def Equivalent (hn : 3 ≤ a+1) (P : Nat) (f : Step a) : Prop :=
  ∀ j rs y, j < stages P → rs.length ≤ pad P → AtStage hn P j rs y →
    ∀ i, i < rs.length → f j rs y i = reference hn P j rs y i

/-- The binary interface can also exploit grid and zero-extension invariants.
    In particular, it has no obligations on inadmissible bit patterns. -/
def CorrectTick (hn : 3 ≤ a+1) (t : Tick P (a+1)) : Prop :=
  ∀ j rs v, j < stages P → rs.length ≤ pad P → AtStage hn P j rs (load v) →
    (∀ i, rs.length ≤ i → load v i = Coordinates.encode (scalar 0)) →
    t j rs v = save P (reference hn P j rs (load v))

def adapt (P : Nat) (f : Step a) : Tick P (a+1) := fun j rs v =>
  save P fun i => if i < rs.length then f j rs (load v) i else Coordinates.encode (scalar 0)

theorem adapt_eq {hn : 3 ≤ a+1} {f : Step a} (hf : Equivalent hn P f) :
    CorrectTick hn (adapt P f) := by
  intro j rs v hj hpad hs _
  apply congrArg (save P)
  funext i
  split
  next hi => exact hf j rs _ hj hpad hs i hi
  next hi => exact (advance_outside hn (scale j) (load v) _ _ (Nat.le_of_not_lt hi)).symm

theorem reference_ok (hn : 3 ≤ a+1) (P : Nat) : Equivalent hn P (reference hn P) := by
  intro j rs y hj hpad hs i hi
  rfl

def clock {N : Nat} (t : Tick P N) (rs : List (Node N)) (boot : Tape P N) : Nat → Tape P N
  | 0 => boot
  | k+1 => t k rs (clock t rs boot k)

def trajectory (hn : 3 ≤ a+1) (P : Nat) (rs : List (Node (a+1))) (j : Nat) : State a :=
  iterate hn rs (degree P (a+1)) (grid P (a+1)) j

variable {hn : 3 ≤ a+1} {rs : List (Node (a+1))} {t : Tick P (a+1)} {z : Tape P (a+1)}

theorem trajectory_load (hp : rs.length ≤ pad P)
    (hv : ∀ i, i < rs.length → ValidCell P (trajectory hn P rs j i)) :
    load (save P (trajectory hn P rs j)) = trajectory hn P rs j := by
  rw [load_save]
  exact iterate_roundtrip hn _ _ j hp hv

/-- Generic clock refinement. The next module discharges both schedule and
    representability from the mixed input flag, including the base case. -/
theorem clock_eq (ht : CorrectTick hn t) (hp : rs.length ≤ pad P)
    (hs : Slots.Mix.Schedule hn rs (degree P (a+1)) (grid P (a+1)) (stages P))
    (hv : ∀ k, k ≤ stages P → ∀ i, i < rs.length → ValidCell P (trajectory hn P rs k i))
    (hz : z = save P (trajectory hn P rs 0)) (hj : j ≤ stages P) :
    clock t rs z j = save P (trajectory hn P rs j) := by
  induction j with
  | zero => exact hz
  | succ j ih =>
    have le := Nat.le_of_lt (show j < stages P from hj)
    have hl := trajectory_load hp (hv j le)
    rw [clock, ih le, ht j rs _ hj hp (by rw [hl]; exact hs.stage le)
      (by rw [hl]; exact fun i hi => iterate_outside hn _ _ j hi), hl]
    rfl

#print axioms save_load
#print axioms load_word
#print axioms adapt_eq
#print axioms reference_ok
#print axioms trajectory_load
#print axioms clock_eq

end CCV.MixedSchedule
