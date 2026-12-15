import CCV.Slots.UnitGraph
import CCV.Capacity.Choose
import CCV.Series.Dense

namespace CCV.Slots.Mix

open CCV.Ball CCV.Spin CCV.Lift CCV.Model
open CCV.Lift.Mixed (net fee observe)

variable {n m : Nat}

def steps (gs : List (Gate n)) := 4096 * Capacity.blocks (gs.countP fee)

def width (n rows h : Nat) := 8 * (h + Series.rounds (rows*n+n+h+8) + 4)

def last (p : Nat) := 2^Series.rounds p - 1

theorem length_eq (p : Nat) : last p + 1 = 2^Series.rounds p :=
  Nat.sub_add_cancel (Nat.two_pow_pos _)

theorem width_ok (hn : 1 ≤ n) (rows h : Nat) :
    rows + n + h + 8 ≤ 2^Series.rounds (rows*n+n+h+8) := by
  have hx := Nat.mul_le_mul_left rows hn
  apply Nat.le_trans _ (Series.rounds_cover _)
  omega

theorem length_ok (p : Nat) : p ≤ last p + 1 := by rw [length_eq]; exact Series.rounds_cover p

variable (hn : 3 ≤ m+1) (x : Nat → Bool) (gs : List (Gate (m+1)))

def bits := width (m+1) (net x gs).rows.length (steps gs)

/-- An exact rational specification of a finite-precision continuation.
    `observe` sees only the computed grid values and the static output kinds. -/
def output : Nat → Option (Val (m+1)) :=
  observe (model hn) x gs (observed hn (net x gs).rows (last (bits x gs)) (2^bits x gs) (steps gs))

def solve : Option (Nat → Option (Val (m+1))) := (check gs).map fun _ => output hn x gs

variable {x gs} {s : Store (Val (m+1))}

theorem schedule (ok : run x gs = some s) :
    Schedule hn (net x gs).rows (last (bits x gs)) (2^bits x gs) (steps gs) := by
  obtain ⟨hv,hx⟩ := admissible hn ok
  exact Schedule.dyadic (Lift.Mixed.wiring ok).1 hv hx (width_ok (by omega : 1 ≤ m+1) _ _)
    (Nat.le_refl _) (length_ok _)

theorem output_eq (ok : run x gs = some s) : output hn x gs = s.out := by
  obtain ⟨hv,hx⟩ := admissible hn ok
  exact readout hn (Capacity.blocks_pos _) ok (Nat.le_of_lt (Capacity.blocks_spec _).1) hv hx
    (width_ok (by omega : 1 ≤ m+1) _ _) (Nat.le_refl _) (length_ok _)

theorem solve_eq (x : Nat → Bool) (gs : List (Gate (m+1))) :
    solve hn x gs = (run x gs).map Store.out := by
  rw [solve, check_eq_map_run x]
  cases ok : run x gs with
  | none => rfl
  | some s => exact congrArg some (output_eq hn ok)

#print axioms schedule
#print axioms output_eq
#print axioms solve_eq

end CCV.Slots.Mix
