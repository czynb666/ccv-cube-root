import CCV.Sharing.DivSize
import CCV.Sharing.Patch

namespace CCV.Sharing
open Words Replay

variable {α β : Type} {b H t i j k n : Nat}

private theorem leftGate {p : Build α} {q : α → Build β} (h : i < (p b).size) :
    (seqB p q b).gate i = (p b).gate i := ite_eq_left h

private theorem rightGate {p : Build α} {q : α → Build β} (h : (p b).size = n) :
    (seqB p q b).gate (n+i) = (q (p b).out (b+n)).gate i := by
  simp only [seqB, h, ite_eq_right (show ¬ n+i < n by omega), Nat.add_sub_cancel_left]

private theorem laneGate {p : Nat → Build α} (hj : j < n) :
    (parB k n p b).gate (i*n+j) = (p i (b+i*n)).gate j := by
  have he : (i*n+j)/n = i ∧ (i*n+j)%n = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hj),
      Nat.div_eq_of_lt hj, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj, Nat.zero_add]
    exact ⟨rfl, rfl⟩
  simp only [parB, he.1, he.2]

/-- Each row of the square uses bit `i` as the common right pin. -/
theorem timesB_row_gate (H b : Nat) (x y : Bus) (hi : i < t) (hj : j < t) :
    (timesB H t x y b).gate (i * shiftedPartialN t + (1+j)) = .bin .and (x j) (y i) := by
  have hl : 1+j < shiftedPartialN t := Nat.add_lt_add_left hj 1
  rw [timesB, mulWordB, leftGate, laneGate hl, shiftedPartialB]
  · rw [rightGate (p := treeLitB false) (n := 1) rfl]
    rfl
  · exact lane_bound hi hl

private def pin (h : Nat) := slots h + (slots h - 1)

private theorem pin_lt (h : Nat) : pin h < slots (h+1) := by
  rw [pin, slots_step]
  omega

private theorem xor_pin (h b l r : Nat) (c : Expr) (src : Bus) :
    slot src (h+2) (.xor (.xor (.var l) (.var r)) c) b (pin h) =
      .bin .and (src r) (src r) := by
  have hp := slots_pos h
  rw [slot, nodeGate, ite_eq_left (pin_lt h), slot, nodeGate, pin,
    ite_eq_right (by omega : ¬ slots h + (slots h - 1) < slots h),
    ite_eq_left (by omega : slots h + (slots h - 1) < slots h + slots h),
    Nat.add_sub_cancel_left, slot, padGate, ite_eq_left rfl]

private theorem addPin_lt (H : Nat) : pin (2*H+2) < slots (2*H+4) := by
  have hl : pin (2*H+2) < slots (2*H+3) := pin_lt (2*H+2)
  rw [slots_step (2*H+3)]
  omega

private theorem add_pin (H b : Nat) (x y : Bus) (hi : i < t) :
    (addB H t x y b).gate (i * slots (2*H+4) + pin (2*H+2)) = .bin .and (y i) (y i) := by
  rw [addB, patches, laneGate (addPin_lt H)]
  have hp := xor_pin (2*H+2) (b+i*slots (2*H+4)) i (t+i)
    (carry H i Expr.var (rhsPorts t) (.lit false)) (arithSrc t x y 0)
  have he : arithSrc t x y 0 (t+i) = y i := by
    rw [arithSrc, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  rw [he] at hp
  exact hp

private theorem round_bound (H t : Nat) (hj : j < k) :
    ladderN H t j + ladderStepN H t ≤ ladderN H t k := by
  rw [← ladderN_succ, ladderN, ladderN]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _

/-- Later rounds leave the entire earlier block at its original address. -/
theorem ladderB_round (s b : Nat) (z : Bus) (hj : j < k) (hi : i < ladderStepN H t) :
    let a := (ladderB H t s z j b).out
    (ladderB H t s z k b).gate (ladderN H t j + i) =
      (ladderStepB H t (s*2^j) a.1 a.2 (b + ladderN H t j)).gate i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [ladderB]
    by_cases h : j = k
    · subst j
      exact rightGate (ladderB_size H t s z k b)
    · have hj' : j < k := by omega
      rw [leftGate]
      · exact ih hj'
      · rw [ladderB_size]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) (round_bound H t hj')

/-- Distinct locations in the square and the geometric-sum adder read exactly
    the same old power bit. The latter gate is the adder's right-input buffer. -/
theorem ladderB_shared (H s b : Nat) (z : Bus) (hj : j < k) (hi : i < t) :
    let a := (ladderB H t s z j b).out.1 i
    let p := ladderB H t s z k b
    let base := ladderN H t j
    ∃ u v, u < timesN H t ∧ timesN H t + unitN t ≤ v ∧ v < ladderStepN H t ∧
      base + u < base + v ∧ base + v < p.size ∧
      p.gate (base + u) = .bin .and a a ∧ p.gate (base + v) = .bin .and a a := by
  let u := i * shiftedPartialN t + (1+i)
  let v := i * slots (2*H+4) + pin (2*H+2)
  have hu : u < timesN H t := Nat.lt_of_lt_of_le
    (lane_bound hi (show 1+i < shiftedPartialN t from Nat.add_lt_add_left hi 1))
    (Nat.le_add_right _ _)
  have hv : v < addN H t := lane_bound hi (addPin_lt H)
  have hu' : u < ladderStepN H t := Nat.lt_of_lt_of_le hu (Nat.le_add_right _ _)
  have hv' : timesN H t + (unitN t + v) < ladderStepN H t := by unfold ladderStepN; omega
  dsimp only
  refine ⟨u, timesN H t + (unitN t + v), hu, by omega, hv', by omega, ?_, ?_, ?_⟩
  · rw [ladderB_size]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hv' _) (round_bound H t hj)
  · rw [ladderB_round s b z hj hu', ladderStepB, leftGate]
    · exact timesB_row_gate H _ _ _ hi hi
    · rw [timesB_size]; exact hu
  · rw [ladderB_round s b z hj hv', ladderStepB, rightGate (timesB_size _ _ _ _ _),
      rightGate (unitB_size _ _ _), leftGate]
    · exact add_pin H _ _ _ hi
    · rw [addB_size]; exact hv

/-- Both division results end with one full-width mux. -/
def divMuxRoot (b n W i : Nat) : Nat :=
  root (b + (n - chooseN (divBits W)) + i * slots 3) 3

theorem divPickB_root (t : Nat) (test : Bus) (f : Nat → Bus) (k lo b i : Nat) :
    (divPickB t test f (k+1) lo b).out i =
      root (b + divPickN t k + divPickN t k + i * slots 3) 3 := by
  rw [divPickB]
  simp only [seqB, divPickB_size]
  rfl

theorem divideB_root (W : Nat) (x y : Bus) (b i : Nat) :
    (divideB W x y b).out i = divMuxRoot b (divideN W) W i := by
  simp only [divideB, divRunB, seqB, pureB, lowB_size, quotientB, divLeadB_size, parB,
    Bits.rounds, divPickB_root, divMuxRoot, divideN, quotientN, divPickN_succ]
  simp only [← Nat.add_assoc, Nat.add_sub_cancel]

theorem nearestB_root (W : Nat) (x y : Bus) (b i : Nat) :
    (nearestB W x y b).out i = divMuxRoot b (nearestN W) W i := by
  simp only [nearestB, seqB, divRunB_size, adjustB, timesB_size, subB_size, addB_size, uleB_size,
    incB_size, divMuxRoot, nearestN, adjustN, ← Nat.add_assoc, Nat.add_sub_cancel]
  rfl

#print axioms timesB_row_gate
#print axioms ladderB_round
#print axioms ladderB_shared
#print axioms divideB_root
#print axioms nearestB_root

end CCV.Sharing
