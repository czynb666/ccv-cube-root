import CCV.MixedSchedule.BoundsSize
import CCV.MixedDag.Tape

namespace CCV.MixedSchedule.Bounds

open Replay (sizeBits)

variable {L c d x P N : Nat}

theorem bank_layout (P N : Nat) :
    pad P * (N * width P N) = coords P N * width P N :=
  (Nat.mul_assoc _ _ _).symm

/-- For the flattened increment system this is the entire `u,A,Q` tape,
    including all zero coefficients and both orders of each pair. -/
theorem dense_layout (P N H : Nat) :
    let v := variables P N
    MixedDag.inputBits v H = (v + v^2 + v^3) * (H+2) := by
  intro v
  rw [MixedDag.inputBits, MixedDag.inputWords, Nat.pow_succ v 2, Nat.pow_two]

theorem Bound.dense (h : Bound L c d x) :
    Bound L (c*3) (d*3) (MixedDag.inputWords x) := by
  unfold Bound
  rw [Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
  refine Nat.le_trans ?_ (Nat.pow_le_pow_left h 3)
  rw [MixedDag.inputWords, Nat.pow_succ _ 2, Nat.pow_two]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
  omega

/-- `d=2` uses independent dimension bounds. `d=1` charges coordinates to
    actual record fields. The last two counts sum slots, not Boolean gates. -/
structure Budget (P N L d : Nat) : Prop where
  rows : Bound L 5 1 (pad P)
  steps : Bound L 12 1 (stages P + 1)
  coordinates : Bound L 5 d (coords P N)
  ellLog : ell P N ≤ 13 + d * sizeBits L
  ellSize : Bound L 4 1 (ell P N)
  ellPower : Bound L 14 d (2^ell P N)
  precision : Bound L 16 1 (bits P N)
  gridBits : Bound L 16 1 (Series.rounds (grid P N + 1))
  word : Bound L 16 1 (width P N)
  orders : Bound L 17 1 (degree P N + 1)
  bank : Bound L 21 (d+1) (coords P N * width P N)
  vars : Bound L 22 (d+1) (variables P N)
  terms : Bound L 66 ((d+1)*3) (MixedDag.inputWords (variables P N))
  history : Bound L 33 (d+2) ((stages P + 1) * (coords P N * width P N))
  systems : Bound L 78 ((d+1)*3+1) (stages P * MixedDag.inputWords (variables P N))

private theorem pad_le (hp : P ≤ L) : Bound L 5 1 (pad P) := by
  rw [Bound, Nat.pow_one, pad]
  omega

theorem of_coords (hp : P ≤ L) (hn : N ≤ L) (hd : 1 ≤ d) (hd' : d ≤ 2)
    (hc : Bound L 5 d (coords P N)) : Budget P N L d := by
  have hu : L+2 ≤ (L+2)^d := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0 < L+2) hd
  have hh : Bound L 12 1 (stages P + 1) := by
    rw [Bound, Nat.pow_one]
    have := stages_le P
    omega
  let t := coords P N + N + stages P + 8
  have ht : Bound L 13 d t := by
    have := stages_le P
    unfold Bound at hc ⊢
    unfold t
    omega
  have hel : ell P N ≤ 13 + d * sizeBits L := ht.rounds_le (Nat.le_add_right t 2)
  have hpow : Bound L 14 d (2^ell P N) := by
    have h := Series.rounds_upper (show 0 < t by unfold t; omega)
    change 2^ell P N < 2*t at h
    unfold Bound at ht ⊢
    omega
  have hs : sizeBits L ≤ L+2 := (Nat.log2_lt (by omega : L+2 ≠ 0)).mpr Nat.lt_two_pow_self
  have he : Bound L 4 1 (ell P N) := by
    rw [Bound, Nat.pow_one]
    have := Nat.mul_le_mul hd' hs
    omega
  have hw : Bound L 16 1 (width P N) := by
    have := stages_le P
    unfold Bound at he ⊢
    rw [Nat.pow_one] at he ⊢
    unfold width bits
    omega
  have hb : Bound L 16 1 (bits P N) := hw.mono (by unfold width; omega)
  have hg : Bound L 16 1 (Series.rounds (grid P N + 1)) :=
    hw.mono (by rw [grid_length]; unfold width; omega)
  have ho : Bound L 17 1 (degree P N + 1) := by
    have := (truncation P N).2.2
    unfold Bound at hb ⊢
    omega
  have hv : Bound L 22 (d+1) (variables P N) := by
    rw [variables, Nat.mul_comm]
    exact hc.mul (ho.mono (Nat.le_succ _))
  have hbank := hc.mul hw
  refine ⟨pad_le hp, hh, hc, hel, he, hpow, hb, hg, hw, ho, hbank, hv, hv.dense, ?_, ?_⟩
  · rw [Nat.mul_comm]
    exact hbank.mul hh
  · rw [Nat.mul_comm (stages P)]
    exact hv.dense.mul (hh.mono (Nat.le_succ _))

theorem dimensions (hp : P ≤ L) (hn : N ≤ L) : Budget P N L 2 :=
  of_coords hp hn (by decide) (by decide) ((pad_le hp).mul
    (show Bound L 0 1 N by rw [Bound, Nat.pow_one, Nat.pow_zero, Nat.one_mul]; omega))

theorem parameters (P N : Nat) : Budget P N (P+N) 2 := dimensions (by omega) (by omega)

/-- Keep the logarithm and the cube-root term separate in the word lengths. -/
theorem Budget.precisions (h : Budget P N L d) :
    let r := stages P + d * sizeBits L + 17
    bits P N ≤ 8*r ∧ width P N ≤ 9*r ∧ degree P N + 1 < 16*r ∧
      Series.rounds (bits P N) ≤ 16 + sizeBits L := by
  intro r
  have he := h.ellLog
  have hb : bits P N ≤ 8*r := by unfold bits r; omega
  have ho := (truncation P N).2.2
  have hr := h.precision.rounds_le (Nat.le_add_right (bits P N) 2)
  exact ⟨hb, by unfold width r at *; omega, by omega, by omega⟩

/-- The unflattened layout has one matrix, one ordered tensor and the
    coefficient table including order zero. It fits the flattened budget. -/
theorem Budget.raw_terms (h : Budget P N L d) :
    let C := coords P N
    Bound L 66 ((d+1)*3) (C^2 + C^3 + C*(degree P N+1)) := by
  intro C
  let v := variables P N
  have hd : 2 ≤ degree P N := by
    have hb := (truncation P N).2.1
    unfold bits at hb
    omega
  have hv : 2*C ≤ v := Nat.mul_le_mul_right _ hd
  have hc : C ≤ v := by omega
  have h2 : C + C^2 ≤ v^2 := by
    by_cases hz : C = 0
    · simp [hz]
    · rw [Nat.pow_two, Nat.pow_two, Nat.add_comm, ← Nat.mul_succ]
      exact Nat.mul_le_mul hc (by omega)
  have h3 := Nat.pow_le_pow_left hc 3
  have he : C*(degree P N+1) = v+C := by rw [Nat.mul_succ, Nat.mul_comm C]; rfl
  apply h.terms.mono
  rw [he]
  have hw : MixedDag.inputWords v = v + v^2 + v^3 := by
    rw [MixedDag.inputWords, Nat.pow_succ v 2, Nat.pow_two]
  rw [hw]
  omega

/-- Logarithmic address fields and the two doubling counts used by the
    flattened series system. No iteration invariant or coefficient bound. -/
theorem Budget.addresses (h : Budget P N L d) (hd : 0 < d) :
    let w := sizeBits L
    let v := variables P N
    sizeBits (pad P) ≤ 5+w ∧ sizeBits (stages P) ≤ 12+w ∧
    sizeBits (coords P N) ≤ 5+d*w ∧ sizeBits (ell P N) ≤ 4+w ∧
    sizeBits (bits P N) ≤ 16+w ∧ sizeBits (width P N) ≤ 16+w ∧
    sizeBits (degree P N) ≤ 17+w ∧ sizeBits (coords P N * width P N) ≤ 21+(d+1)*w ∧
    sizeBits v ≤ 22+(d+1)*w ∧ sizeBits (MixedDag.inputWords v) ≤ 66+((d+1)*3)*w ∧
    Series.rounds v ≤ 22+(d+1)*w ∧ Series.rounds (v+1) ≤ 22+(d+1)*w := by
  intro w v
  have short {a z : Nat} (b : Bound L a 1 z) : sizeBits z ≤ a+w := by
    simpa only [Nat.one_mul] using b.log (by decide)
  exact ⟨short h.rows, short (h.steps.mono (Nat.le_succ _)), h.coordinates.log hd,
    short h.ellSize, short h.precision, short h.word, short (h.orders.mono (Nat.le_succ _)),
    h.bank.log (Nat.succ_pos _), h.vars.log (Nat.succ_pos _), h.terms.log (by omega),
    h.vars.rounds_le (Nat.le_add_right _ 2), h.vars.rounds⟩

#print axioms bank_layout
#print axioms dense_layout
#print axioms Bound.dense
#print axioms of_coords
#print axioms dimensions
#print axioms parameters
#print axioms Budget.precisions
#print axioms Budget.raw_terms
#print axioms Budget.addresses

end CCV.MixedSchedule.Bounds
