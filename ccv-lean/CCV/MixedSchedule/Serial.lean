import CCV.MixedSchedule.Bank
import CCV.Words.Carry

namespace CCV.MixedSchedule

variable {P N u v w : Nat}

def pair (i : Fin u) (j : Fin v) : Fin (u*v) :=
  ⟨i.val*v+j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right v i.isLt)⟩

def splitAt (k : Fin (u*v)) : Fin u × Fin v :=
  have hv : 0 < v := Nat.pos_of_ne_zero (fun h => by have := k.isLt; simp [h] at this)
  (⟨k.val/v, (Nat.div_lt_iff_lt_mul hv).mpr k.isLt⟩, ⟨k.val%v, Nat.mod_lt k.val hv⟩)

theorem split_pair (i : Fin u) (j : Fin v) : splitAt (pair i j) = (i,j) := by
  apply Prod.ext <;> apply Fin.ext <;>
    simp only [pair, splitAt, Nat.add_comm (i.val*v), Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt j.isLt),
      Nat.div_eq_of_lt j.isLt, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]

theorem pair_split (k : Fin (u*v)) : pair (splitAt k).1 (splitAt k).2 = k := by
  apply Fin.ext
  simp only [pair, splitAt, Nat.mul_comm (k.val/v) v, Nat.div_add_mod]

def wordLE (f : Fin w → Bool) : BitVec w :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem wordLE_at (f : Fin w → Bool) (j : Fin w) :
    (wordLE f).getLsbD j.val = f j := by
  change (BitVec.ofBoolListLE (List.ofFn f)).getLsbD j.val = _
  rw [BitVec.getLsbD_ofBoolListLE]
  simp [List.getD, j.isLt]

abbrev Tape (P N : Nat) := Fin (coords P N * width P N) → Bool

def pin (i : Fin (pad P)) (c : Fin N) (j : Fin (width P N)) : Fin (coords P N * width P N) :=
  pair (pair i c) j

def send (b : Bank P N) : Tape P N := fun k =>
  let r := splitAt (u := coords P N) (v := width P N) k
  let q := splitAt (u := pad P) (v := N) r.1
  (b q.1 q.2).getLsbD r.2.val

def takeBank (f : Tape P N) : Bank P N := fun i c => wordLE fun j => f (pin i c j)

theorem send_pin (b : Bank P N) (i : Fin (pad P)) (c : Fin N) (j : Fin (width P N)) :
    send b (pin i c j) = (b i c).getLsbD j.val := by
  simp only [send, pin, coords, split_pair]

theorem take_send (b : Bank P N) : takeBank (send b) = b := by
  funext i c
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact (wordLE_at (fun t => send b (pin i c t)) ⟨j,hj⟩).trans (send_pin b i c _)

theorem send_take (f : Tape P N) : send (takeBank f) = f := by
  funext k
  let r := splitAt (u := coords P N) (v := width P N) k
  let q := splitAt (u := pad P) (v := N) r.1
  have h : pin q.1 q.2 r.2 = k := by
    exact (congrArg (fun z => pair z r.2) (pair_split (u := pad P) (v := N) r.1)).trans
      (pair_split (u := coords P N) (v := width P N) k)
  rw [← h, send_pin, takeBank, wordLE_at]

private theorem digit_eq (n j : Nat) : n.testBit j = Encoding.Extra.digit n j := by
  induction j generalizing n with
  | zero => exact Nat.testBit_zero n
  | succ j ih => rw [Nat.testBit_succ, ih, Encoding.Extra.digit]

theorem word_sval {x : Words.Word} {ρ : Nat → Bool} {v : BitVec w}
    (h : ∀ j, j < w → (x j).eval ρ = v.getLsbD j) : Words.sval ρ w x = v.toInt := by
  have he : Words.val ρ w x = v.toNat := by
    refine Eq.trans (Encoding.Extra.val_congr (y := Encoding.Extra.binary v.toNat) (σ := ρ) ?_)
      (Encoding.Extra.val_binary ρ v.isLt)
    exact fun j hj => (h j hj).trans (digit_eq v.toNat j)
  have hc := Words.val_eq_sval ρ w x
  rw [he] at hc
  have hf := Words.sval_fits ρ w x
  rw [BitVec.toInt_eq_toNat_cond]
  cases w with
  | zero => simp [Words.sval, show v.toNat = 0 from he.symm]
  | succ w =>
    rw [Words.fitsSigned_succ] at hf
    rw [Nat.pow_succ] at hc ⊢
    split <;> omega

/-- A value-independent input slice, with the same indexing as `pin`. -/
def laneWord (i : Fin (pad P)) (c : Fin N) : Words.Word := fun j =>
  .var ((i.val*N + c.val)*width P N + j)

theorem lane_sval (b : Bank P N) (i : Fin (pad P)) (c : Fin N) :
    Words.sval (Encoding.Extra.extend (send b)) (width P N) (laneWord i c) = (b i c).toInt := by
  apply word_sval
  intro j hj
  let t := pin i c ⟨j,hj⟩
  change Encoding.Extra.extend (send b) t.val = _
  rw [Encoding.Extra.extend, dite_eq_left t.isLt]
  exact send_pin b i c ⟨j,hj⟩

#print axioms take_send
#print axioms send_take
#print axioms word_sval
#print axioms lane_sval

end CCV.MixedSchedule
