import CCV.Replay.Dag

namespace CCV.Generator.Gates

open CCV.Replay

/-- `h` low position bits and one high bit for the side of the comparator. -/
def width (h : Nat) := 2 ^ (h + 1)

def addr (h s j : Nat) := s * width h + j

def lane (h : Nat) (b : Bool) (j : Nat) := j + b.toNat * 2 ^ h

def op (b : Bool) : Op := if b then .or else .and

/-- Pair adjacent lanes. The lower half of the next row gets the minima,
    the upper half the maxima. Both halves read exactly the same pairs. -/
def record (h i : Nat) : Gate :=
  match i / width h with
  | 0 => .inp i
  | s + 1 =>
    let k := i % width h
    let j := k % 2 ^ h
    .bin (op (decide (2 ^ h ≤ k))) (addr h s (2*j)) (addr h s (2*j+1))

variable {h s i j k : Nat}

theorem width_eq (h : Nat) : width h = 2 ^ h * 2 := Nat.pow_succ _ _

theorem lane_lt (b : Bool) (hj : j < 2 ^ h) : lane h b j < width h := by
  cases b <;> simp [lane, width_eq] <;> omega

theorem split_lane (hk : k < width h) : ∃ b j, j < 2 ^ h ∧ k = lane h b j := by
  by_cases hl : k < 2 ^ h
  · exact ⟨false, k, hl, by simp [lane]⟩
  rw [width_eq] at hk
  exact ⟨true, k - 2 ^ h, by omega, by simp [lane]; omega⟩

theorem split_addr (hi : i < (h+2) * width h) :
    ∃ s b j, s < h+2 ∧ j < 2 ^ h ∧ i = addr h s (lane h b j) := by
  have hw : 0 < width h := Nat.two_pow_pos _
  obtain ⟨b, j, hj, he⟩ := split_lane (Nat.mod_lt i hw)
  refine ⟨i / width h, b, j, (Nat.div_lt_iff_lt_mul hw).mpr hi, hj, ?_⟩
  rw [addr, ← he, Nat.mul_comm, Nat.div_add_mod]

theorem unpack (s : Nat) (hk : k < width h) :
    addr h s k / width h = s ∧ addr h s k % width h = k := by
  rw [addr, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hk),
    Nat.div_eq_of_lt hk, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk, Nat.zero_add]
  exact ⟨rfl, rfl⟩

theorem record_zero (hk : k < width h) : record h (addr h 0 k) = .inp (addr h 0 k) := by
  rw [record, (unpack 0 hk).1]

theorem record_succ (s : Nat) (b : Bool) (hj : j < 2 ^ h) :
    record h (addr h (s+1) (lane h b j)) =
      .bin (op b) (addr h s (2*j)) (addr h s (2*j+1)) := by
  have u := unpack (s+1) (lane_lt b hj)
  have e : decide (2 ^ h ≤ lane h b j) = b := by
    cases b <;> simp [lane, Nat.not_le_of_gt hj]
  rw [record, u.1]
  simp only [u.2, e]
  rw [lane, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

def dag (h : Nat) : Dag where
  size := (h+2) * width h
  inputs := width h
  gate := record h
  wf := by
    intro i hi
    obtain ⟨s,b,j,_,hj,rfl⟩ := split_addr hi
    cases s with
    | zero =>
      rw [record_zero (lane_lt b hj)]
      simpa only [Gate.Valid, addr, Nat.zero_mul, Nat.zero_add] using lane_lt b hj
    | succ s =>
      rw [record_succ s b hj]
      simp only [Gate.Valid, addr, Nat.succ_mul]
      have := width_eq h
      omega

theorem addr_lt (hs : s < h+2) (hk : k < width h) : addr h s k < (dag h).size := by
  have a := Nat.mul_le_mul_right (width h) (show s+1 ≤ h+2 from hs)
  rw [Nat.succ_mul] at a
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) a

theorem gate_zero (hk : k < width h) : (dag h).gate (addr h 0 k) = .inp (addr h 0 k) :=
  record_zero hk

theorem gate_succ (s : Nat) (b : Bool) (hj : j < 2 ^ h) :
    (dag h).gate (addr h (s+1) (lane h b j)) =
      .bin (op b) (addr h s (2*j)) (addr h s (2*j+1)) := record_succ s b hj

theorem parents {o : Op} {l r : Nat} (hi : i < (dag h).size)
    (hg : (dag h).gate i = .bin o l r) : l + 1 = r ∧ l ≠ r ∧ r < i := by
  have hr := ((dag h).bin_lt hi hg).2
  obtain ⟨s,b,j,_,hj,rfl⟩ := split_addr hi
  cases s with
  | zero => rw [gate_zero (lane_lt b hj)] at hg; contradiction
  | succ s =>
    rw [gate_succ s b hj] at hg
    cases hg
    exact ⟨rfl, Nat.ne_of_lt (Nat.lt_succ_self _), hr⟩

theorem depth_at (hs : s < h+2) (hk : k < width h) : (dag h).depth (addr h s k) = s := by
  induction s generalizing k with
  | zero => exact (dag h).depth_inp (addr_lt hs hk) (gate_zero hk)
  | succ s ih =>
    obtain ⟨b, j, hj, rfl⟩ := split_lane hk
    have hl : 2*j < width h := by rw [width_eq]; omega
    have hr : 2*j+1 < width h := by rw [width_eq]; omega
    rw [(dag h).depth_bin (addr_lt hs hk) (gate_succ s b hj), ih (by omega) hl,
      ih (by omega) hr, Nat.max_self]

theorem depth (hi : i < (dag h).size) :
    (dag h).depth i = i / width h ∧ (dag h).depth i ≤ h+1 := by
  obtain ⟨s,b,j,hs,hj,rfl⟩ := split_addr hi
  rw [depth_at hs (lane_lt b hj), (unpack s (lane_lt b hj)).1]
  exact ⟨rfl, by omega⟩

#print axioms gate_succ
#print axioms parents
#print axioms depth

end CCV.Generator.Gates
