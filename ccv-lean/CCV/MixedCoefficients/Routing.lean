import CCV.MixedCoefficients.Arithmetic

namespace CCV.MixedCoefficients
open CCV.MixedTensor CCV.MixedSeries

def fblock (w s : Nat) (f : Nat → Fraction) (j : Nat) : Fraction :=
  if s ≤ j ∧ j < s+w then f (j-s) else fzero

/-- Only the order of the second address can contribute to the convolution. -/
def fpairs (P k t a i : Nat) (f : Nat → Nat → Fraction) (j l : Nat) : Fraction :=
  let d := l / (P*(k+1))
  if d < t then
    fblock (k+1) (start P k (t-d-1) a) (fun c =>
      fblock (k+1) (start P k d i) (f c) l) j
  else fzero

variable {b w s P k t a i : Nat}

theorem good_block {f : Nat → Fraction} {x : Series.Seq}
    (h : ∀ c, Good b (f c) (x c)) (j : Nat) :
    Good b (fblock w s f j) (block w s x j) := by
  unfold fblock block
  split
  · exact h _
  · exact Good.zero b

private theorem rs_select (f : Series.Seq) (d : Nat) (h : ∀ i, d ≠ i → f i = 0) (t : Nat) :
    Series.rs t f = if d < t then f d else 0 := by
  induction t with
  | zero => simp [Series.rs_zero]
  | succ t ih =>
    rw [Series.rs_succ, ih]
    by_cases he : d = t
    · subst d
      rw [ite_eq_left (Nat.lt_succ_self t), ite_eq_right (Nat.lt_irrefl t), Rat.zero_add]
    · simp only [h t he, Rat.add_zero, show d < t+1 ↔ d < t by omega]

theorem good_pairs {f : Nat → Nat → Fraction} {x : Nat → Series.Seq}
    (hi : i < P) (h : ∀ c e, Good b (f c e) (x c e)) (j l : Nat) :
    Good b (fpairs P k t a i f j l)
      (pairs (k+1) t (fun d => start P k (t-d-1) a) (fun d => start P k d i) x j l) := by
  let d := l / (P*(k+1))
  unfold pairs
  rw [rs_select _ d]
  · unfold fpairs
    dsimp only [d]
    split
    · exact good_block (fun c => good_block (h c) l) j
    · exact Good.zero b
  · intro e he
    have hl : ¬ (start P k e i ≤ l ∧ l < start P k e i + (k+1)) :=
      fun h' => he (Nat.succ.inj (block_level hi h'))
    simp only [block, ite_eq_right hl, ite_self]

#print axioms good_pairs

end CCV.MixedCoefficients
