import CCV.MixedSchedule.ReadoutPriority
import CCV.Encoding.ExtraBits

namespace CCV.MixedSchedule

open Spin

variable {a P : Nat}

/-- Optional signal interface for a single terminal row. -/
theorem readout_correct (hn : 3 ≤ a+1) (v : Cell P (a+1)) (u : Model.Val (a+1))
    (hp : (Congruence.tensorRep hn).PD (Coordinates.decode (loadCell v)))
    (hc : Lift.Mixed.Close (model hn) u ((model hn).bounded (Coordinates.decode (loadCell v)))) :
    readout u.kind v = u := by
  rw [readout_eq hn _ v hp]
  exact Lift.Mixed.decode_correct (concrete_laws hn (r := 1) Rat.le_refl).toOrderLaws
    (concrete_angles hn) (by omega) hc

#print axioms readout_eq
#print axioms readout_correct

namespace Readout

open Words Model

variable {n : Nat}

/-- One row in little-endian word order, followed by its kind (plane = true). -/
def pins (k : Kind) (v : Cell P n) (j : Nat) : Bool :=
  if j = n*width P n then (match k with | .bit => false | .plane => true)
  else if h : j / width P n < n then (v ⟨j / width P n,h⟩).getLsbD (j % width P n)
  else false

private theorem digits {w : Nat} (ρ : Nat → Bool) (addr : Nat → Nat) (v : BitVec (w+1))
    (h : ∀ i, i < w+1 → ρ (addr i) = v.getLsbD i) :
    sval ρ (w+1) (fun i => .var (addr i)) = v.toInt := by
  have hf : FitsSigned (w+1) v.toInt := by
    rw [fitsSigned_succ, Int.natCast_pow, Int.cast_ofNat_Int]
    have lo := v.le_toInt
    have hi := v.toInt_le
    simp only [Nat.add_sub_cancel] at lo hi
    omega
  have e : (v.toInt % Series.radix (w+1)).toNat = v.toNat := by
    rw [Series.radix, ← BitVec.toNat_ofInt, BitVec.ofInt_toInt]
  have hl := SeriesDag.sval_literal ρ hf
  rw [e] at hl
  have he : val ρ w (fun i => .var (addr i)) = val ρ w (fun i => .lit (v.toNat.testBit i)) :=
    Encoding.Extra.val_congr (fun i hi => h i (by omega))
  rw [← hl, sval, sval, he, Expr.eval, Expr.eval, h w (by omega)]
  rfl

theorem pins_inputs (k : Kind) (v : Cell P n) : Inputs (rowAddress P n 0) (pins k v) v := by
  intro i
  apply digits
  intro j hj
  change j < width P n at hj
  change pins k v (rowAddress P n 0 i j) = (v i).getLsbD j
  have hw : 0 < width P n := Nat.succ_pos _
  have hi : i.val * width P n + j < n*width P n := by
    have e := Nat.mul_le_mul_right (width P n) i.isLt
    rw [Nat.succ_mul] at e
    omega
  rw [rowAddress, Nat.zero_mul, Nat.zero_add, pins.eq_def, ite_eq_right (Nat.ne_of_lt hi)]
  simp only [Nat.add_comm (i.val * width P n), Nat.add_mul_div_right _ _ hw,
    Nat.div_eq_of_lt hj, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj,
    dite_eq_left i.isLt]

/-- One-hot Boolean output, indexed by a candidate value, not by input data. -/
def decoder (P : Nat) (u : Val (a+1)) : Expr :=
  let plane := Expr.var ((a+1)*width P (a+1))
  let out := output P (rowAddress P (a+1) 0)
  .or (.and (.not plane) (out .bit u)) (.and plane (out .plane u))

theorem decoder_eval (k : Kind) (v : Cell P (a+1)) (u : Val (a+1)) :
    (decoder P u).eval (pins k v) = true ↔ readout k v = u := by
  have hk : pins k v ((a+1)*width P (a+1)) = (match k with | .bit => false | .plane => true) :=
    ite_eq_left rfl
  cases k <;> simp only [decoder, Expr.eval, hk, Bool.not_false, Bool.not_true, Bool.true_and,
    Bool.false_and, Bool.or_false, Bool.false_or, output_eval (pins_inputs _ v)]

theorem decoder_eq (hn : 3 ≤ a+1) (k : Kind) (v : Cell P (a+1))
    (hp : (Congruence.tensorRep hn).PD (Coordinates.decode (loadCell v))) (u : Val (a+1)) :
    (decoder P u).eval (pins k v) = true ↔
      Lift.Mixed.decode (model hn) k (Coordinates.decode (loadCell v)) = u := by
  rw [decoder_eval, readout_eq hn k v hp]

theorem decoder_depth (P : Nat) (u : Val (a+1)) :
    (decoder P u).depth ≤ latency P (a+1) 8 + 2*Series.rounds (a+1) + 6 := by
  have := output_depth P (rowAddress P (a+1) 0) .bit u
  have := output_depth P (rowAddress P (a+1) 0) .plane u
  simp only [decoder, Expr.depth]; omega

#print axioms pins_inputs
#print axioms decoder_eval
#print axioms decoder_eq
#print axioms decoder_depth

end Readout
end CCV.MixedSchedule
