import CCV.EngineCursor.Base

namespace CCV.EngineCursor.Literal
open BuildCursor IndexExpr Series SeriesDag

variable {W j : Nat}

theorem radix_bit (k : Nat) (hj : j < W) :
    (radix k % radix W).toNat.testBit j = decide (j = k) := by
  rw [radix, radix, ← Int.natCast_emod, Int.toNat_natCast, Nat.testBit_mod_two_pow]
  simp [hj, Nat.testBit_two_pow, eq_comm]

/-- Add a multiple of the modulus first, so that even k >= W needs no case split. -/
theorem neg_radix_bit (k : Nat) (hj : j < W) :
    (-radix k % radix W).toNat.testBit j = decide (k ≤ j) := by
  have h : -radix k % radix W = (((2^W - 1) * 2^k : Nat) : Int) % radix W := by
    have e : ((2^W - 1 : Nat) : Int) = radix W - 1 := by
      have := Nat.two_pow_pos W
      unfold radix
      omega
    rw [Int.natCast_mul, e, Int.sub_mul, Int.one_mul, Int.sub_eq_add_neg, Int.add_comm,
      Int.add_mul_emod_self_left]
    rfl
  rw [h, radix, ← Int.natCast_emod, Int.toNat_natCast, Nat.testBit_mod_two_pow,
    Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one]
  simp [hj, show j - k < W by omega]

private theorem alternating (n : Nat) : (-1 : Int)^n = if n % 2 < 1 then 1 else -1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Int.pow_succ, ih]
    split <;> split <;> first | decide | omega

variable {z i : Nat}

private def plan (W : E) (g : E → GateExpr 1) : Plan Wire :=
  straight W (fun b => b.wk + .var 0) (fun _ => g)

/-- Only the gate selector is restricted to the allocated width. The output
    function agrees at every index, as required for symbolic composition. -/
private theorem plan_models {W : E} {g : E → GateExpr 1} {x : Int}
    (hg : ∀ j, val z i j < val z i W → (g j).eval z (arg i) =
      .lit ((x % radix (val z i W)).toNat.testBit (val z i j))) :
    Models z i (BusOK z i) (plan W g) (zlitB (val z i W) x) := by
  unfold plan
  apply straight_models
  · intro b
    exact (Nat.mul_one _).symm
  · intro b t
    change wireVal z i b.wk t + t = val z i b + t * 1 + 0
    rw [wk, Nat.mul_one, Nat.add_zero]
  · intro b j hj
    change val z i j < val z i W * 1 at hj
    rw [Nat.mul_one] at hj
    change (g j).eval z (arg i) = Sharing.padGate 0
      (.lit ((x % radix (val z i W)).toNat.testBit (val z i j / 1))) (val z i j % 1)
    rw [Nat.div_one, Nat.mod_one]
    exact hg j hj

private def negGate (k j : E) : GateExpr 1 := .branch j k (.lit false) (.lit true)

private def posGate (k j : E) : GateExpr 1 := .branch k j (.lit false) (negGate k j)

private theorem eval_negGate (k j : E) (hj : val z i j < W) :
    (negGate k j).eval z (arg i) =
      .lit ((-radix (val z i k) % radix W).toNat.testBit (val z i j)) := by
  rw [neg_radix_bit _ hj]
  simp only [negGate, GateExpr.eval, val]
  split
  · next h => simp [Nat.not_le.mpr h]
  · next h => simp [Nat.le_of_not_lt h]

private theorem eval_posGate (k j : E) (hj : val z i j < W) :
    (posGate k j).eval z (arg i) =
      .lit ((radix (val z i k) % radix W).toNat.testBit (val z i j)) := by
  rw [radix_bit _ hj]
  simp only [posGate, negGate, GateExpr.eval, val]
  split
  · next h => simp [Nat.ne_of_gt h]
  split
  · next h => simp [Nat.ne_of_lt h]
  · simp [show j.eval z (arg i) = k.eval z (arg i) by omega]

def zero (W : E) := plan W (fun _ => .lit false)
def pos (W B : E) := plan W (posGate B)
def neg (W B : E) := plan W (negGate B)
def one (W : E) := pos W 0

def plus (W B m n : E) := plan W (fun j =>
  .branch n 1 (posGate ((n+1)*B*m) j) (.lit false))

def minus (W B m n : E) := plan W (fun j =>
  let k := (n+1)*B*m
  .branch ((n+1)%2) 1 (posGate k j) (negGate k j))

theorem zero_models (W : E) : Models z i (BusOK z i) (zero W) (zlitB (val z i W) 0) := by
  apply plan_models
  intro j _
  simp [GateExpr.eval]

theorem pos_models (W B : E) : Models z i (BusOK z i) (pos W B)
    (zlitB (val z i W) (radix (val z i B))) :=
  plan_models (eval_posGate B)

theorem neg_models (W B : E) : Models z i (BusOK z i) (neg W B)
    (zlitB (val z i W) (-radix (val z i B))) :=
  plan_models (eval_negGate B)

theorem one_models (W : E) : Models z i (BusOK z i) (one W) (zlitB (val z i W) 1) :=
  pos_models W 0

theorem plus_models (W B m n : E) : Models z i (BusOK z i) (plus W B m n)
    (zlitB (val z i W) (Table.plusVal (val z i B) (val z i m) (val z i n))) := by
  apply plan_models
  intro j hj
  change (if val z i n < 1 then (posGate ((n+1)*B*m) j).eval z (arg i) else
    Replay.Gate.lit false) = _
  simp only [Table.plusVal, Nat.lt_one_iff]
  split
  · exact eval_posGate ((n+1)*B*m) j hj
  · simp

theorem minus_models (W B m n : E) : Models z i (BusOK z i) (minus W B m n)
    (zlitB (val z i W) (Table.minusVal (val z i B) (val z i m) (val z i n))) := by
  apply plan_models
  intro j hj
  let k := (n+1)*B*m
  change (if (val z i n + 1) % 2 < 1 then (posGate k j).eval z (arg i) else
    (negGate k j).eval z (arg i)) = _
  rw [Table.minusVal, alternating]
  split
  · rw [Int.one_mul]
    exact eval_posGate k j hj
  · rw [Int.neg_mul, Int.one_mul]
    exact eval_negGate k j hj

def literals : Literals where
  zero := zero
  one := one
  pos := pos
  neg := neg
  plus := plus
  minus := minus
  zero_models := zero_models
  one_models := one_models
  pos_models := pos_models
  neg_models := neg_models
  plus_models := plus_models
  minus_models := minus_models

#print axioms radix_bit
#print axioms neg_radix_bit
#print axioms zero_models
#print axioms one_models
#print axioms pos_models
#print axioms neg_models
#print axioms plus_models
#print axioms minus_models
#print axioms literals

end CCV.EngineCursor.Literal
