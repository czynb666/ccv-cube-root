import CCV.FullGraph.Bounds
import CCV.HistoryVerifier.General

namespace CCV.MixedHistory
open Replay (sizeBits parameter length_word)
open MixedInput (inputs)
open MixedRoots (scale)
open FullGraph.Packet (pack)

def scaleFactor (R a k : Nat) : Nat := 4 * ((sizeBits (R+k) + 3) + (a+1))
def shapeFactor (R a k : Nat) : Nat := 9 * scaleFactor R a k
def costFactor (R a k r d : Nat) : Nat :=
  (r*6 + 4*d) * (Capacity.blocks R * scaleFactor R a k ^ 4)

variable {R a k T P m r d : Nat}

/-- The assignment table is polynomial in the clock, not necessarily in
    the number of records. Bound all three dimensions before encoding. -/
theorem scale_le (hp : P ≤ R*T) (hm : m ≤ (T+2)^a) :
    sizeBits (scale m P (k+1)) ≤ scaleFactor R a k * sizeBits T := by
  let L := max m (P+(k+1))
  have ht : T+2 ≤ (T+2)^(a+1) := by
    rw [Nat.pow_succ]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _))
  have hb : MixedSchedule.Bounds.Bound T (sizeBits (R+k)) (a+1) L := by
    have hm' : m ≤ (T+2)^(a+1) :=
      Nat.le_trans hm (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ a))
    have hp' := Nat.le_trans hp (Nat.mul_le_mul_left R (show T ≤ (T+2)^(a+1) by omega))
    have hk := Nat.le_mul_of_pos_right k (show 0 < (T+2)^(a+1) by omega)
    have hc : R+k+2 ≤ 2^sizeBits (R+k) := Nat.le_of_lt Nat.lt_log2_self
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right ((T+2)^(a+1)) hc)
    rw [Nat.add_mul, Nat.add_mul]
    unfold L; omega
  have hl := hb.log (Nat.succ_pos _)
  have hn : P+(k+1) ≤ L := Nat.le_max_right ..
  have hi := (MixedInput.input_scale (n := P) (N := k+1)
    (show m ≤ L from Nat.le_max_left ..) (by omega) (by omega)).2
  have hj := HistoryVerifier.log_mono hn
  have hc := Nat.le_mul_of_pos_right (sizeBits (R+k)+3) (show 0 < sizeBits T from Nat.succ_pos _)
  rw [scaleFactor, Nat.mul_assoc 4, Nat.add_mul, scale]
  cases Nat.le_total (P+(k+1)) (inputs m P (k+1)) with
  | inl h => rw [Nat.max_eq_right h]; omega
  | inr h => rw [Nat.max_eq_left h]; omega

theorem shape_le (hp : P ≤ R*T) (hm : m ≤ (T+2)^a) :
    sizeBits (inputs m P (k+1)) + 2*sizeBits P + (parameter (pack m P k)).length ≤
      shapeFactor R a k * sizeBits T := by
  have h := scale_le (k := k) hp hm
  have hi := HistoryVerifier.log_mono
    (show inputs m P (k+1) ≤ scale m P (k+1) from Nat.le_max_right ..)
  have hj := HistoryVerifier.log_mono (MixedInput.n_le m P (k+1))
  have hz := FullGraph.Packet.short m P k
  rw [parameter, length_word, shapeFactor, Nat.mul_assoc 9]
  omega

theorem cost_le (hp : P ≤ R*T) (hm : m ≤ (T+2)^a) :
    r * sizeBits (pack m P k) + 4*(d * FullGraph.order m P (k+1)) ≤
      costFactor R a k r d * (Capacity.blocks T * sizeBits T ^ 4) := by
  have hb : Capacity.blocks P ≤ Capacity.blocks R * Capacity.blocks T := by
    apply Capacity.blocks_le.mpr
    rw [Nat.mul_pow]
    have hr := Nat.le_of_lt (Capacity.blocks_spec R).1
    exact Nat.lt_of_le_of_lt (Nat.le_trans hp (Nat.mul_le_mul_right T hr))
      (Nat.mul_lt_mul_of_pos_left (Capacity.blocks_spec T).1 (Nat.pow_pos (Capacity.blocks_pos R)))
  have ho := Nat.mul_le_mul hb (Nat.pow_le_pow_left (scale_le (k := k) hp hm) 4)
  rw [Nat.mul_pow, Nat.mul_mul_mul_comm (Capacity.blocks R)] at ho
  have hz := Nat.le_trans (FullGraph.Packet.short m P k)
    (Nat.mul_le_mul_left 6 (FullGraph.log_le m P (k+1)))
  refine Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left r hz) _) ?_
  rw [← Nat.mul_assoc r 6, ← Nat.mul_assoc 4 d, ← Nat.add_mul, costFactor, Nat.mul_assoc (r*6+4*d)]
  exact Nat.mul_le_mul_left _ ho

#print axioms scale_le
#print axioms shape_le
#print axioms cost_le

end CCV.MixedHistory
