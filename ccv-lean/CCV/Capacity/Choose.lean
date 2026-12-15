import CCV.Capacity.Scalar
import CCV.Model.BoolEmbed
import CCV.Model.Checking

namespace CCV.Capacity

open CCV.Model

/-- The least positive `m` with `n+1 ≤ m^3`, from the comparison count alone. -/
def blocks : Nat → Nat
  | 0 => 1
  | n+1 => let m := blocks n; if n+1 < m^3 then m else m+1

theorem blocks_spec (n : Nat) : n < (blocks n)^3 ∧ (blocks n - 1)^3 ≤ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [blocks]
    split
    · exact ⟨by assumption, Nat.le.step ih.2⟩
    · have h : (blocks n)^3 < (blocks n + 1)^3 :=
        Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)
      rw [Nat.add_sub_cancel]
      omega

theorem blocks_pos (n : Nat) : 0 < blocks n := by
  have h := (blocks_spec n).1
  apply Nat.pos_of_ne_zero
  intro e
  simp [e] at h

theorem blocks_le {n k : Nat} : blocks n ≤ k ↔ n < k^3 := by
  constructor
  · exact fun h => Nat.lt_of_lt_of_le (blocks_spec n).1 (Nat.pow_le_pow_left h _)
  · intro h
    apply Nat.le_of_not_gt
    intro bad
    exact Nat.not_le_of_gt h (Nat.le_trans (Nat.pow_le_pow_left (by omega) 3) (blocks_spec n).2)

/-- The outer option checks validity. The inner option is an exact rational
read on the compiled network, with no Boolean run or certificate as input. -/
def solveAtCube (x : Nat → Bool) (gs : List BGate) : Option (Nat → Option Bool) :=
  (check (gs.map (BGate.embed 3))).map fun _ => exactAnswer (blocks (gs.countP BGate.isCmp)) x gs

theorem solveAtCube_eq (x : Nat → Bool) (gs : List BGate) :
    solveAtCube x gs = (bRun x gs).map Store.out := by
  rw [solveAtCube, check_eq_map_run x, run_embed]
  cases h : bRun x gs with
  | none => rfl
  | some s =>
    exact congrArg some (exactAnswer_correct (blocks_pos _) (Nat.le_of_lt (blocks_spec _).1) h
      (Nat.le_refl _))

#print axioms blocks_spec
#print axioms blocks_le
#print axioms solveAtCube_eq

end CCV.Capacity
