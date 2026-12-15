import CCV.MixedInput.Signals

namespace CCV.MixedInput
open Model Words Sharing Encoding.Extra.Mixed

abbrev Panel := Nat → Nat → Bool

def numBits (n : Nat) := Encoding.Extra.width (17*n+1)
def numPin (m n N i j : Nat) := pin m n N (4*n+3+i) j

/-- Word interpretation only. The low-to-high digits already occupy separate
    physical output gates of the circuit. -/
def number (n : Nat) (y : Panel) (i : Nat) := val (y (4*n+3+i)) (numBits n) Expr.var
def feeAt (n : Nat) (y : Panel) (i : Nat) := number n y (2*n+i)
def startAt (n : Nat) (y : Panel) (i : Nat) := number n y (3*n+1+i)

variable {m n N i j k p : Nat} {b : Data m n N} {ds : Rows n N}

theorem bits_le (n : Nat) : numBits n ≤ 17*n+1 :=
  (Nat.log2_lt (by omega : 17*n+1 ≠ 0)).mpr Nat.lt_two_pow_self

theorem numPin_safe (m N : Nat) (hi : i < 4*n+2) (hj : j < numBits n) :
    let C := circuit m n N
    numPin m n N i j < C.size ∧ C.depth (numPin m n N i j) ≤ 1152 * Replay.sizeBits (inputs m n N)^2 := by
  have hl : numPin m n N i j < (circuit m n N).size := pin_lt m N (by unfold bands; omega)
    (by have := bits_le n; unfold pitch; omega)
  exact ⟨hl, ((resources m n N).2.2.2 _ hl).1⟩

private theorem bound (n i : Nat) : choices n i ≤ 17*n+1 := by
  rw [choices]
  split
  · omega
  split <;> omega

private theorem digit_zero (j : Nat) : Encoding.Extra.digit 0 j = false := by
  induction j with
  | zero => rfl
  | succ _ ih => exact ih

theorem num_digit (b : Data m n N) (hi : i < 4*n+2) (hk : k < choices n i)
    (hot : ∀ a, a < choices n i → (output b i (col n i a) = true ↔ k = a))
    (hj : j < numBits n) : output b (4*n+3+i) j = Encoding.Extra.digit k j := by
  have hp : j < pitch n := by have := bits_le n; unfold pitch; omega
  by_cases hn : n = 0
  · subst n
    have := bound 0 i
    rw [output_zero b (by unfold bands; omega) hp, show k = 0 by omega, digit_zero]
    simp
    split <;> omega
  have eq (a : Nat) (ha : a < choices n i) :
      (display m n N (links m n N) i (col n i a)).eval (panel b) = true ↔ k = a := by
    have hc : col n i a < pitch n := by
      have := bound n i
      unfold col pitch
      split <;> omega
    rw [← output_pos b hn (by omega) hc, hot a ha]
  apply Bool.eq_iff_iff.mpr
  rw [output_frame b hn (by unfold bands; omega) hp, frame, ite_eq_right (by omega),
    ite_eq_left (by omega), Nat.add_sub_cancel_left, digits, Encoding.eval_anyTree]
  simp only [Expr.eval, Bool.and_eq_true]
  constructor
  · rintro ⟨a, ha, he, hd⟩
    rwa [(eq a ha).mp he]
  · exact fun h => ⟨k, hk, (eq k hk).mpr rfl, h⟩

theorem number_eq (b : Data m n N) (hi : i < 4*n+2) (hk : k < choices n i)
    (hot : ∀ a, a < choices n i → (output b i (col n i a) = true ↔ k = a)) :
    number n (output b) i = k := by
  have fit : k < 2 ^ numBits n := Encoding.Extra.fits (Nat.le_trans (Nat.le_of_lt hk) (bound n i))
  exact Eq.trans (Encoding.Extra.val_congr (x := Expr.var) (y := Encoding.Extra.binary k)
    (σ := fun _ => false) (fun _ hj => num_digit b hi hk hot hj)) (Encoding.Extra.val_binary _ fit)

theorem feeAt_eq (h : Reads b ds) (hi : i ≤ n) :
    feeAt n (output b) i = ((List.ofFn ds).take i).countP Lift.Mixed.fee := by
  have e : choices n (2*n+i) = n+1 := by rw [choices, ite_eq_right (by omega), ite_eq_left (by omega)]
  apply number_eq b (by omega)
  · rw [e]
    have : ((List.ofFn ds).take i).length ≤ n := by simp [Nat.min_eq_left hi, hi]
    exact Nat.lt_succ_of_le (Nat.le_trans List.countP_le_length this)
  intro a ha
  rw [e] at ha
  rw [col, ite_eq_right (by omega)]
  exact fee_iff h hi (by omega)

theorem startAt_eq (h : Reads b ds) (hi : i ≤ n) :
    startAt n (output b) i = (Lift.Mixed.net b.input ((List.ofFn ds).take i)).rows.length := by
  have e : choices n (3*n+1+i) = 17*n+1 := by
    rw [choices, ite_eq_right (by omega), ite_eq_right (by omega)]
  apply number_eq b (by omega)
  · rw [e]
    exact Nat.lt_succ_of_le (Nat.le_trans (Lift.Mixed.row_bound _ _)
      (Nat.mul_le_mul_left _ (by simp [Nat.min_eq_left hi, hi])))
  intro a ha
  rw [e] at ha
  rw [col, ite_eq_right (by omega)]
  exact start_iff h hi (by omega)

theorem totals (h : Reads b ds) :
    feeAt n (output b) n = (List.ofFn ds).countP Lift.Mixed.fee ∧
    startAt n (output b) n = (Lift.Mixed.net b.input (List.ofFn ds)).rows.length := by
  rw [feeAt_eq h (Nat.le_refl n), startAt_eq h (Nat.le_refl n),
    List.take_of_length_le (Nat.le_of_eq List.length_ofFn)]
  exact ⟨rfl, rfl⟩

theorem address_number (h : Reads b ds) (hw : WellTyped (List.ofFn ds))
    (hp : p < 2*n) (hk : k < 17*n)
    (e : (Lift.Mixed.net b.input (List.ofFn ds)).ports.out p = some k) : number n (output b) p = k := by
  have hc : choices n p = 17*n := ite_eq_left hp
  apply number_eq b (by omega) (hc.symm ▸ hk)
  intro r hr
  rw [hc] at hr
  rw [col, ite_eq_left hp, address_iff h hw hp hr, e, Option.some.injEq]

#print axioms numPin_safe
#print axioms num_digit
#print axioms feeAt_eq
#print axioms startAt_eq
#print axioms totals
#print axioms address_number

end CCV.MixedInput
