import CCV.FullGraph.Machine

namespace CCV.FullGraph.Packet
open MixedRoots (scale)

def power (a : Nat) := (a+2)*16
def target (P N : Nat) := Capacity.blocks P * Replay.sizeBits (P+N)^4

variable {m P k N e c d a : Nat}

theorem scale_log (hm : m ≤ (P+N+2)^a) :
    Replay.sizeBits (scale m P N) ≤ power a * Replay.sizeBits (P+N) := by
  have h : MixedSchedule.Bounds.Bound (P+N) 0 (power a) (scale m P N) := by
    rw [MixedSchedule.Bounds.Bound,Nat.pow_zero,Nat.one_mul]
    exact MixedGraph.envelope a m P N hm
  simpa only [Nat.zero_add] using h.log (by unfold power; omega)

theorem order_le (hm : m ≤ (P+N+2)^a) : order m P N ≤ (power a)^4 * target P N := by
  rw [order,target,Nat.mul_left_comm ((power a)^4),← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (scale_log hm) 4)

theorem bits_le (hm : m ≤ (P+(k+1)+2)^a) :
    Replay.sizeBits (pack m P k) ≤ 6*power a * Replay.sizeBits (P+(k+1)) := by
  rw [Nat.mul_assoc]
  exact Nat.le_trans (short m P k) (Nat.mul_le_mul_left _ (scale_log hm))

theorem size_le (hn : 3 ≤ k+1) (e d : Nat) (hm : m ≤ (P+(k+1)+2)^a) :
    (net hn e d m P).size ≤ (P+(k+1)+2)^(power a * 6 * rank e d) := by
  rw [Nat.pow_mul,Nat.pow_mul]
  exact Nat.le_trans (net_bound hn e d m P)
    (Nat.pow_le_pow_left (Nat.le_trans (range m P k).2
      (Nat.pow_le_pow_left (MixedGraph.envelope a m P (k+1) hm) 6)) _)

def charge (e d a : Nat) := (extra e d * 6 + 36*d) * (power a)^4

theorem work_le (e d : Nat) (hm : m ≤ (P+(k+1)+2)^a) :
    extra e d * Replay.sizeBits (pack m P k) + 36*(d * order m P (k+1)) ≤ charge e d a * target P (k+1) := by
  have h := Nat.le_trans (short m P k) (Nat.mul_le_mul_left 6 (log_le m P (k+1)))
  rw [charge,Nat.mul_assoc (_+_),Nat.add_mul,Nat.mul_assoc (extra e d),Nat.mul_assoc 36]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left (extra e d) h) _)
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 6 (order_le hm)))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (order_le hm))))

#print axioms scale_log
#print axioms order_le
#print axioms size_le
#print axioms work_le

end CCV.FullGraph.Packet
