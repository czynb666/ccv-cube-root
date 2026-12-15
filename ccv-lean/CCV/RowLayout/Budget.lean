import CCV.RowLayout.Compile

namespace CCV.RowLayout
open Sharing Replay

/-- With no records the field width has no representation in the input.
    Canonicalizing it prevents an uncharged size parameter. -/
def field (w n : Nat) := if n = 0 then 0 else w
def circuit (w n m cap : Nat) := dag (field w n) n m cap
def terminal (w n m : Nat) := address (field w n) n m
def flag (w n m : Nat) := acceptPin (field w n) n m
def cost (w n m : Nat) := gates (field w n) n m
def latency (w n m : Nat) := depth (field w n) n m
def addrBits (L : Nat) := 140 * sizeBits L

theorem field_mul (w n : Nat) : n * Encoding.stride (field w n) = n * Encoding.stride w := by
  cases n <;> simp [field]

theorem field_decode (w n : Nat) (bs : List Bool) :
    Encoding.decodeBits (field w n) n bs = Encoding.decodeBits w n bs := by
  cases n with
  | zero => simp [Encoding.decodeBits, Encoding.decodeNet]
  | succ => simp [field]

theorem field_inputs (w n m : Nat) : inputs (field w n) n m = inputs w n m := by
  rw [inputs, field_mul]; rfl

theorem real_scale (w n m : Nat) :
    Encoding.scale (field w n) n m ≤ inputs w n m + 3 := by
  unfold inputs Encoding.stride Encoding.scale
  rw [Nat.mul_add, Nat.mul_add]
  by_cases h : n = 0
  · simp [h, field]
  · have := Nat.le_mul_of_pos_left w (by omega : 0 < n)
    rw [field, ite_eq_right h]
    omega

theorem height_le (w n m : Nat) :
    Encoding.height (field w n) n m ≤ sizeBits (inputs w n m) + 1 := by
  have hs := real_scale w n m
  have hp : inputs w n m + 2 < 2^sizeBits (inputs w n m) := Nat.lt_log2_self
  unfold Encoding.height
  have ne : Encoding.scale (field w n) n m ≠ 0 := by unfold Encoding.scale; omega
  change (Encoding.scale (field w n) n m).log2 < _
  rw [Nat.log2_lt ne, Nat.pow_succ]
  omega

theorem latency_le (w n m : Nat) : latency w n m ≤ 153 * sizeBits (inputs w n m) ^ 2 := by
  let s := sizeBits (inputs w n m)
  have hs : 2 ≤ s := by
    have hp : inputs w n m + 2 < 2^s := Nat.lt_log2_self
    apply Nat.le_of_not_lt
    intro bad
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : s ≤ 1)
    omega
  have hh : Encoding.height (field w n) n m ≤ s + 1 := height_le w n m
  have ht : steps (field w n) n m ≤ 3*s := by unfold steps; omega
  have hd : wide (field w n) n m + 1 ≤ 51*s := by unfold wide; omega
  refine Nat.le_trans (Nat.mul_le_mul ht hd) (Nat.le_of_eq ?_)
  change 3*s*(51*s) = 153*s^2
  rw [Nat.mul_mul_mul_comm, Nat.pow_two]

private theorem slot_le (w n m : Nat) :
    slots (wide (field w n) n m) ≤ (64 * (inputs w n m + 2)) ^ 16 := by
  have hp : Encoding.scale (field w n) n m ≠ 0 := by unfold Encoding.scale; omega
  have h := Nat.log2_self_le hp
  have hs := real_scale w n m
  have hpow : 2^(Encoding.height (field w n) n m + 4) ≤ 64 * (inputs w n m + 2) := by
    rw [Nat.pow_add, Encoding.height, Nat.pow_succ]
    omega
  refine Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans ?_ (Nat.pow_le_pow_left hpow 16))
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold wide; omega)

theorem size_exact (w n m cap : Nat) :
    (circuit w n m cap).inputs = inputs w n m ∧
    (circuit w n m cap).size = inputs w n m + cost w n m := by
  have a := resource (field w n) n m cap
  exact ⟨a.1.trans (field_inputs w n m), a.2.1.trans (congrArg (· + cost w n m) (field_inputs w n m))⟩

theorem size_le (w n m cap : Nat) :
    (circuit w n m cap).size ≤ (64 * (inputs w n m + 2)) ^ 20 := by
  let L := inputs w n m
  let U := 64 * (L+2)
  have hs : Encoding.scale (field w n) n m ≤ L+3 := real_scale w n m
  have hn : n ≤ L := by unfold Encoding.scale at hs; omega
  have hh : Encoding.height (field w n) n m ≤ L+3 := by
    have ne : Encoding.scale (field w n) n m ≠ 0 := by unfold Encoding.scale; omega
    exact Nat.le_trans ((Nat.log2_lt ne).mpr Nat.lt_two_pow_self) hs
  have ht : steps (field w n) n m ≤ U := by unfold steps U; omega
  have hb : bands n ≤ U := by unfold bands U; omega
  have hp : pitch n ≤ U := by
    have := Series.rounds_le (11*n)
    unfold pitch SeriesDag.stride SeriesDag.Layout.signals U
    omega
  have hc : cost w n m ≤ U^19 := by
    refine Nat.le_trans (Nat.mul_le_mul ht (Nat.mul_le_mul (Nat.mul_le_mul hb hp)
      (slot_le w n m))) (Nat.le_of_eq ?_)
    change U * (U * U * U^16) = U^19
    rw [← Nat.pow_two, ← Nat.pow_add, Nat.mul_comm, ← Nat.pow_succ]
  have hu : 2 ≤ U := by unfold U; omega
  have hx : L ≤ U^19 := by
    have : L ≤ U^1 := by rw [Nat.pow_one]; unfold U; omega
    exact Nat.le_trans this (Nat.pow_le_pow_right (by omega) (by decide))
  rw [(size_exact w n m cap).2]
  refine Nat.le_trans (Nat.add_le_add hx hc) ?_
  change U^19 + U^19 ≤ U^20
  rw [← Nat.mul_two, Nat.pow_succ U 19]
  exact Nat.mul_le_mul_left _ hu

theorem size_polynomial (w n m cap : Nat) :
    (circuit w n m cap).size ≤ (inputs w n m + 2) ^ 140 := by
  let L := inputs w n m
  have h : 64 ≤ (L+2)^6 := Nat.pow_le_pow_left (by omega : 2 ≤ L+2) 6
  have e : 64 * (L+2) ≤ (L+2)^7 := by
    rw [Nat.pow_succ _ 6]; exact Nat.mul_le_mul_right _ h
  refine Nat.le_trans (size_le _ _ _ _) ?_
  rw [show 140 = 7*20 from rfl, Nat.pow_mul]
  exact Nat.pow_le_pow_left e 20

theorem address_space (w n m cap : Nat) :
    (circuit w n m cap).size ≤ 2 ^ addrBits (inputs w n m) :=
  Nat.le_trans (size_polynomial w n m cap) (polynomial_fit _ 140)

theorem all_depth (w n m cap : Nat) {i : Nat} (hi : i < (circuit w n m cap).size) :
    (circuit w n m cap).depth i ≤ 153 * sizeBits (inputs w n m) ^ 2 :=
  Nat.le_trans ((resource (field w n) n m cap).2.2 i hi) (latency_le w n m)

#print axioms size_exact
#print axioms size_le
#print axioms size_polynomial
#print axioms address_space
#print axioms all_depth

end CCV.RowLayout
