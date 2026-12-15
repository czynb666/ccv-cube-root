import CCV.HistoryVerifier.Enumerate

namespace CCV.HistoryVerifier
open Replay Schedule Verify Prog

theorem log_le (n : Nat) : sizeBits n ≤ n+2 := by
  apply (Nat.log2_lt (show n+2 ≠ 0 by omega)).mpr
  exact Nat.lt_two_pow_self

theorem log_add (n m : Nat) : sizeBits (n+m) ≤ sizeBits n + sizeBits m := by
  apply (Nat.log2_lt (show n+m+2 ≠ 0 by omega)).mpr
  rw [Nat.pow_add]
  have lt : n+m+2 < (n+2)*(m+2) := by rw [Nat.add_mul, Nat.mul_add]; omega
  exact Nat.lt_of_lt_of_le lt (Nat.mul_le_mul (Nat.le_of_lt Nat.lt_log2_self)
    (Nat.le_of_lt Nat.lt_log2_self))

theorem log_twice (n : Nat) : sizeBits (2*n) ≤ 2*sizeBits n := by
  rw [Nat.two_mul, Nat.two_mul]; exact log_add n n

theorem counter_bits (p : Nat) : sizeBits (2^p+1) ≤ p+3 := by
  apply (Nat.log2_lt (show (2:Nat)^p+1+2 ≠ 0 from Nat.succ_ne_zero _)).mpr
  rw [Nat.pow_add]
  have := Nat.two_pow_pos p
  omega

private theorem gather_le (n m b : Nat) :
    gatherCost n m b ≤ b + n + 7*m + 2*(n*(m*2)) + 8 := by
  change sizeBits (n+1) + n*(m*2) + max
    (sizeBits (m+1) + m*2 + max b (2 + m*2)) (m*2+n*(m*2)) ≤ _
  have hn := log_le (n+1)
  have hm := log_le (m+1)
  omega

namespace Instance

/-- Fixed alphabet, number of tapes and states of the fixed controls. -/
def constants (M : Machine) (g : Gen) :=
  M.tapes + M.width + M.tapes*(M.width*2) + fields M + sizeBits M.states + sizeBits g.states + 10

variable (e : Instance)

def short := e.p + e.U + sizeBits e.x.length + sizeBits e.T + sizeBits e.d.L +
  2*sizeBits e.d.n + e.d.params.length + 1

private def single := e.short + constants e.M e.gen
private def batch := e.single + fields e.M * (e.single*2)

private theorem W_le : e.W ≤ e.single := by
  have h₁ := log_add e.T e.d.L
  have h₂ := log_add (e.T + e.d.L) (2*e.d.n)
  have h₃ := log_add (e.T + e.d.L + 2*e.d.n) e.M.states
  have h₄ := log_twice e.d.n
  unfold W single short constants; omega

private theorem addr_le : e.addrLen ≤ 3*e.single := by
  have hw := e.W_le
  have hf := log_le (fields e.M)
  have hk := log_le e.W
  unfold addrLen
  unfold single short constants at *; omega

theorem call_le : e.callCost ≤ 24*e.single := by
  have h₁ := log_add (2*e.x.length) (e.p+1)
  have h₂ := log_twice e.x.length
  have h₃ := log_le (e.p+1)
  have h₄ := e.addr_le
  unfold callCost allowance
  unfold single short constants at *; omega

private theorem early_le (w : Nat) :
    e.fullCost ≤ 32*e.single ∧ e.portCost w ≤ w + 32*e.single := by
  have h₁ := e.call_le
  have h₂ := log_le (e.d.params.length+1)
  have h₃ := log_add e.d.L 1
  have h₄ : sizeBits 1 = 2 := by decide
  unfold fullCost portCost Device.space Virtual.cost Virtual.overhead bitCost
  unfold single short constants at *; omega

private theorem sizes : width (Raw e.M e.W) ≤ e.batch ∧ width (Values e.M) ≤ e.batch ∧
    width (View e.M) ≤ e.batch ∧ width (Entry e.M e.W) ≤ 2*e.batch := by
  let a := fields e.M * (e.W * 2)
  let b := e.M.tapes*(e.M.width*2)
  change a ≤ e.batch ∧ b ≤ e.batch ∧ e.M.tapes * (e.M.width*1) ≤ e.batch ∧ a+b ≤ 2*e.batch
  have ha : a ≤ fields e.M * (e.single * 2) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ e.W_le)
  have hb : b ≤ e.single := by unfold b single constants; omega
  have hc : e.M.tapes * (e.M.width*1) ≤ b := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by decide))
  unfold batch; omega

private theorem row_le (w : Nat) : e.rowCost w ≤ w + 50*e.batch := by
  have h₁ := gather_le (fields e.M) e.W e.callCost
  have h₂ := gather_le e.M.tapes e.M.width (e.portCost w)
  obtain ⟨a,b,_,c⟩ := e.sizes
  have ha : fields e.M * (e.W * 2) ≤ e.batch := a
  have hb : e.M.tapes * (e.M.width * 2) ≤ e.batch := b
  have h₃ := (e.early_le w).2
  have h₄ := e.call_le
  have h₅ := e.W_le
  have h₆ : fields e.M + e.M.tapes + e.M.width + 8 ≤ e.single := by unfold single constants; omega
  have h₇ : e.single ≤ e.batch := Nat.le_add_right ..
  unfold rowCost loadCost; omega

private theorem frame_le : frame e.M e.W e.T ≤ 6*e.batch := by
  obtain ⟨_,_,a,b⟩ := e.sizes
  have h₁ := log_add e.T 2
  have h₂ := e.W_le
  have h₃ : sizeBits e.T + 10 ≤ e.single := by unfold single short constants; omega
  have h₄ : e.single ≤ e.batch := Nat.le_add_right ..
  have h₅ : sizeBits 2 = 3 := by decide
  unfold frame; omega

private theorem total_le (w : Nat) : e.space w ≤ 2*w + 180*e.batch := by
  have h₁ := counter_bits e.p
  have h₂ := e.frame_le
  have h₃ := e.row_le w
  obtain ⟨a,b⟩ := e.early_le w
  have h₄ : e.p + 10 ≤ e.single := by unfold single short constants; omega
  have h₅ : e.single ≤ e.batch := Nat.le_add_right ..
  unfold space trialCost; omega

def overhead (M : Machine) (g : Gen) :=
  180 * ((1 + fields M * 2) * (1 + constants M g))

/-- All scans and all `2^p` trials share storage. In particular there is
    no factor of `T`, `p`, or circuit depth on the supplier budget. -/
theorem space_le (w : Nat) : e.space w ≤ 2*w + overhead e.M e.gen * e.short := by
  refine Nat.le_trans (e.total_le w) (Nat.add_le_add_left ?_ _)
  have pos : 0 < e.short := Nat.succ_pos _
  have h : e.single ≤ (1 + constants e.M e.gen) * e.short := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pos) _
  have hb : e.batch = (1+fields e.M*2) * e.single := by
    rw [batch, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm 2]
  rw [hb, overhead, Nat.mul_assoc 180, Nat.mul_assoc (1 + fields _ * 2)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)

#print axioms counter_bits
#print axioms space_le

end Instance
end CCV.HistoryVerifier
