import CCV.MixedSchedule.Base

namespace CCV.MixedSchedule.Boot

open Spin Words

variable {a w k : Nat}

/-- A little-endian bus, with no carry or sign conversion at the interface. -/
def word (w : Nat) (x : Nat → Bool) : BitVec w :=
  BitVec.ofNat w (val x w (fun i => .var (0+i)))

theorem word_bit (x : Nat → Bool) (hk : k < w) : (word w x).getLsbD k = x k := by
  change (word w x).toNat.testBit k = _
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (val_lt _ _ _),
    Encoding.testBit_val_var x 0 hk, Nat.zero_add]

theorem word_eq (x : Nat → Bool) (v : BitVec w)
    (h : ∀ k, k < w → x k = v.getLsbD k) : word w x = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact (word_bit x hi).trans (h i hi)

def raw (v : Option (Coordinates.Data a)) (c : Fin (a+1)) : Rat :=
  component (v.getD (Coordinates.encode (scalar 0))) c

/-- No restoration of the omitted coordinate is needed to produce a stored bit. -/
def localWord (P : Nat) (v : Option (Coordinates.Data a)) (c : Fin (a+1)) :=
  BitVec.ofInt (width P (a+1)) (Grid.code (grid P (a+1)) (raw v c))

theorem component_rounded (P : Nat) (v : Option (Coordinates.Data a)) (c : Fin (a+1)) :
    component (rounded P v) c = Grid.decode (grid P (a+1)) (Grid.code (grid P (a+1)) (raw v c)) := by
  let x := v.getD (Coordinates.encode (scalar 0))
  cases c using Fin.cases with
  | zero => rfl
  | succ i =>
    change (Grid.rounded (grid P (a+1)) (Coordinates.decode x)).z i.castSucc =
      Grid.decode _ (Grid.code _ (x.2 i))
    rw [Grid.rounded_coord _ _ _ i.isLt, Coordinates.decode, Grid.coord _ _ _ i.isLt]
    rfl

theorem localWord_eq (P : Nat) (v : Option (Coordinates.Data a)) (c : Fin (a+1)) :
    localWord P v c = packCell P (rounded P v) c := by
  rw [localWord, packCell, component_rounded]
  congr 1
  symm
  apply Series.encode_of_cast
  rw [Grid.decode, grid, Rat.natCast_pow, Rat.natCast_ofNat,
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (by decide)))]

theorem localWord_none (P : Nat) (c : Fin (a+1)) : localWord P none c = 0 := by
  have hz : raw none c = 0 := by cases c using Fin.cases <;> rfl
  have he (g : Nat) : Grid.code g 0 = 0 := by
    apply Words.roundGrid_exact (Rat.den_pos 0) rfl
    simp
  rw [localWord, hz, he]
  simp

#print axioms word_eq
#print axioms localWord_eq
#print axioms localWord_none

end CCV.MixedSchedule.Boot
