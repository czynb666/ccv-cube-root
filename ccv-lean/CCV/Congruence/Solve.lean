import CCV.Congruence.Spectra
import CCV.Congruence.Boot
import CCV.Slots.Schedule
import CCV.Capacity.Choose
import CCV.Series.Dense

namespace CCV.Congruence

open CCV.Ball CCV.Spin CCV.Model CCV.Lift CCV.Lift.Mixed
open CCV.Slots.Mix (Schedule Stage iterate scale spent)

variable {n m i j : Nat}

namespace Params

/-- The scale count uses only paid gates. The coordinate budget covers all
    rows, not merely the external ports or the paid gates. -/
def stages (gs : List (Gate n)) := 4096 * Capacity.blocks (gs.countP fee)
def coords (gs : List (Gate n)) := 17 * gs.length * n
def ell (gs : List (Gate n)) := Series.rounds (coords gs + n + stages gs + 8)
def bits (gs : List (Gate n)) := 8 * (stages gs + ell gs + 4)
def degree (gs : List (Gate n)) := 2^(Series.rounds (bits gs)) - 1
def grid (gs : List (Gate n)) := 2^(bits gs)

theorem coord_bound (x : Nat → Bool) (gs : List (Gate n)) :
    (net x gs).rows.length * n ≤ coords gs := Nat.mul_le_mul_right n (row_bound x gs)

theorem covering (x : Nat → Bool) (gs : List (Gate (m+1))) :
    (net x gs).rows.length + (m+1) + stages gs + 8 ≤ 2^(ell gs) := by
  have hw := coord_bound x gs
  rw [Nat.mul_succ] at hw
  exact Nat.le_trans (by omega : _ ≤ coords gs + (m+1) + stages gs + 8) (Series.rounds_cover _)

theorem truncation (gs : List (Gate n)) :
    degree gs + 1 = 2^(Series.rounds (bits gs)) ∧
    bits gs ≤ degree gs + 1 ∧ degree gs + 1 < 2 * bits gs := by
  have he : degree gs + 1 = 2^(Series.rounds (bits gs)) :=
    Nat.sub_add_cancel (Nat.two_pow_pos _)
  rw [he]
  exact ⟨rfl, Series.rounds_cover _, Series.rounds_upper (by unfold bits; omega)⟩

end Params

open Params (stages degree grid)

variable (hn : 3 ≤ m+1) {x : Nat → Bool} {gs : List (Gate (m+1))} {s : Store (Val (m+1))}

theorem compiled_schedule (ok : run x gs = some s) :
    Schedule hn (net x gs).rows (degree gs) (grid gs) (stages gs) :=
  Schedule.dyadic (wiring ok).1 (slots_legal hn ok) (unit_spectra hn ok)
    (Params.covering x gs) (Nat.le_refl _) (Params.truncation gs).2.1

/-- Initial coordinates are taken directly from independent gate tables. -/
def start (gs : List (Gate (m+1))) (i : Nat) : Coordinates.Data m :=
  let u := ((Boot.table hn gs)[i]?.join).getD (Coordinates.encode (scalar 0))
  Coordinates.encode (Grid.rounded (grid gs) (Coordinates.decode u))

def state (x : Nat → Bool) (gs : List (Gate (m+1))) : Nat → Nat → Coordinates.Data m
  | 0 => start hn gs
  | k+1 => Slots.Mix.advance hn (scale k) (net x gs).rows (state x gs k) (degree gs) (grid gs)

theorem state_eq (ok : run x gs = some s) (j : Nat) :
    state hn x gs j = iterate hn (net x gs).rows (degree gs) (grid gs) j := by
  induction j with
  | zero =>
    funext i
    rw [state, start, ← Boot.table_eq hn ok]
    rfl
  | succ k ih => rw [state, iterate, ih]

theorem iteration (ok : run x gs = some s) (hj : j ≤ stages gs) :
    Stage hn (scale j) (net x gs).rows (state hn x gs j)
      (degree gs) (grid gs) (2^(stages gs + 2)) (spent m (grid gs) (stages gs) j) := by
  rw [state_eq hn ok]
  exact (compiled_schedule hn ok).stage hj

theorem all_accurate (ok : run x gs = some s) (hi : i < (net x gs).rows.length) :
    Accurate hn (exactRow hn x gs (radius (Capacity.blocks (gs.countP fee))) i)
      (Coordinates.decode (state hn x gs (stages gs) i)) := by
  have h := (compiled_schedule hn ok).accurate hi
  rw [slots_value hn ok _ hi] at h
  rw [state_eq hn ok]
  exact h

/-- A purely coordinate-based evaluator. After the static check, the only
    observation is taken from the rounded finite coefficient iteration. -/
def recoverAll (x : Nat → Bool) (gs : List (Gate (m+1))) : Nat → Option (Val (m+1)) :=
  Lift.Mixed.observe (model hn) x gs fun i => if i < (net x gs).rows.length then
    some (Coordinates.decode (state hn x gs (stages gs) i)) else none

theorem rounded_readout (ok : run x gs = some s) : recoverAll hn x gs = s.out := by
  rw [recoverAll, state_eq hn ok]
  exact Slots.Mix.readout hn (Capacity.blocks_pos _) ok (Nat.le_of_lt (Capacity.blocks_spec _).1)
    (slots_legal hn ok) (unit_spectra hn ok) (Params.covering x gs)
    (Nat.le_refl _) (Params.truncation gs).2.1

def solve (x : Nat → Bool) (gs : List (Gate (m+1))) : Option (Nat → Option (Val (m+1))) :=
  (check gs).map fun _ => recoverAll hn x gs

theorem solve_eq (x : Nat → Bool) (gs : List (Gate (m+1))) :
    solve hn x gs = (run x gs).map Store.out := by
  rw [solve, check_eq_map_run x]
  cases h : run x gs with
  | none => rfl
  | some s => exact congrArg some (rounded_readout hn h)

#print axioms Params.covering
#print axioms Params.truncation
#print axioms compiled_schedule
#print axioms state_eq
#print axioms iteration
#print axioms all_accurate
#print axioms rounded_readout
#print axioms solve_eq

end CCV.Congruence
