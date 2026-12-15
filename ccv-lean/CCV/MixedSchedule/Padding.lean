import CCV.MixedSchedule.Bank

namespace CCV.MixedSchedule

open Spin Slots
open Slots.Mix (Node initial advance iterate)

variable {P a L g i : Nat} {rs : List (Node (a+1))}

theorem round_zero (g : Nat) : Grid.rounded (m := a) g (scalar 0) = scalar 0 := by
  have he : Grid.code g 0 = 0 := by
    apply Words.roundGrid_exact (Rat.den_pos 0) rfl
    simp
  have hd : Grid.decode g 0 = 0 := by rw [Grid.decode, Rat.intCast_zero, Rat.div_def, Rat.zero_mul]
  change Grid.restore (Grid.decode g (Grid.code g 0)) (fun _ => Grid.decode g (Grid.code g 0)) = _
  simp only [he, hd]
  exact Grid.restore_exact (centered_scalar 0)

private theorem zero_value (L a : Nat) :
    Table.value (fun _ : Fin (L+1) => Coordinates.encode (scalar (n := a+1) 0)) = scalar 0 := by
  let T : Table L a := fun _ => Coordinates.encode (scalar 0)
  have h (i : Nat) : T.coeff i = scalar 0 := by
    rw [Table.coeff]
    split
    · exact Coordinates.recover (centered_scalar 0)
    · rfl
  suffices ∀ k, Spin.eval T.coeff k = scalar 0 from this _
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [Spin.eval, ih, h, scl_scalar, Rat.mul_zero, Spin.Mixed.add_zero]

theorem advance_outside (hn : 3 ≤ a+1) (r : Rat) (y : Nat → Coordinates.Data a)
    (L g : Nat) (hi : rs.length ≤ i) :
    advance hn r rs y L g i = Coordinates.encode (scalar 0) := by
  rw [Slots.Mix.advance, Slots.Mix.tables, Slots.Mix.sweep, dite_eq_right (Nat.not_lt.mpr hi),
    Table.next, zero_value, round_zero]

theorem iterate_outside (hn : 3 ≤ a+1) (L g j : Nat) (hi : rs.length ≤ i) :
    iterate hn rs L g j i = Coordinates.encode (scalar 0) := by
  cases j with
  | zero =>
    rw [iterate, initial, Slots.Mix.base, Lift.read_outside _ hi, Option.getD_none,
      Coordinates.recover (centered_scalar 0), round_zero]
  | succ j => rw [iterate, advance_outside _ _ _ _ _ hi]

theorem snapshot_zero {y : Nat → Coordinates.Data a} {i : Fin (pad P)}
    (hi : y i = Coordinates.encode (scalar 0)) (c : Fin (a+1)) : snapshot P y i c = 0 := by
  rw [snapshot, hi, packCell, component_zero, Series.encode_zero]
  simp

theorem snapshot_outside (hn : 3 ≤ a+1) (L g j : Nat) {i : Fin (pad P)} (hi : rs.length ≤ i.val)
    (c : Fin (a+1)) : snapshot P (iterate hn rs L g j) i c = 0 :=
  snapshot_zero (iterate_outside hn L g j hi) c

theorem iterate_roundtrip (hn : 3 ≤ a+1) (L g j : Nat) (hp : rs.length ≤ pad P)
    (hv : ∀ i, i < rs.length → ValidCell P (iterate hn rs L g j i)) :
    receive (snapshot P (iterate hn rs L g j)) = iterate hn rs L g j := by
  apply receive_snapshot
  · intro i _
    by_cases hi : i < rs.length
    · exact hv i hi
    · rw [iterate_outside _ _ _ _ (Nat.le_of_not_lt hi)]
      exact valid_zero P a
  · exact fun i hi => iterate_outside hn L g j (Nat.le_trans hp hi)

#print axioms advance_outside
#print axioms iterate_outside
#print axioms snapshot_outside
#print axioms iterate_roundtrip

end CCV.MixedSchedule
