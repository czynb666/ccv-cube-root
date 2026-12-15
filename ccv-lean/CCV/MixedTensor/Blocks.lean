import CCV.MixedTensor.Core

namespace CCV.MixedTensor

open CCV.Series (Seq rs rs_zero rs_succ rs_congr rs_add)

private theorem rs_vanish {n : Nat} {f : Seq} (h : ∀ j, j < n → f j = 0) : rs n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rs_succ, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n),
      Rat.add_zero]

private theorem rs_split (a b : Nat) (f : Seq) :
    rs (a+b) f = rs a f + rs b (fun c => f (a+c)) := by
  induction b with
  | zero => rw [Nat.add_zero, rs_zero, Rat.add_zero]
  | succ b ih => rw [Nat.add_succ, rs_succ, ih, rs_succ b, Rat.add_assoc]

private theorem rs_swap (m n : Nat) (f : Nat → Nat → Rat) :
    rs m (fun j => rs n (fun l => f j l)) = rs n (fun l => rs m (fun j => f j l)) := by
  induction n with
  | zero => exact rs_vanish (fun _ _ => rfl)
  | succ n ih => simp only [rs_succ, rs_add, ih]

theorem block_eval {n w s : Nat} (f x : Seq) (h : s+w ≤ n) :
    rs n (fun j => block w s f j * x j) = rs w (fun c => f c * x (s+c)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  let g : Seq := fun j => block w s f j * x j
  have outside (j : Nat) (hj : ¬ (s ≤ j ∧ j < s+w)) : g j = 0 := by
    simp only [g, block, ite_eq_right hj, Rat.zero_mul]
  have left : rs s g = 0 := rs_vanish fun j hj => outside j (by omega)
  have right : rs r (fun j => g (s+w+j)) = 0 := rs_vanish fun j _ => outside _ (by omega)
  change rs (s+w+r) g = _
  rw [rs_split (s+w) r, rs_split s w, left, right, Rat.zero_add, Rat.add_zero]
  apply rs_congr
  intro c hc
  simp only [g, block, ite_eq_left (show s ≤ s+c ∧ s+c < s+w by omega), Nat.add_sub_cancel_left]

/-- Each convolution summand contributes separately, even for coincident blocks. -/
theorem pairs_eval {n w t : Nat} (s u : Nat → Nat) (f : Nat → Nat → Rat) (x : Seq)
    (hs : ∀ b, b < t → s b+w ≤ n) (hu : ∀ b, b < t → u b+w ≤ n) :
    rs n (fun j => rs n (fun l => pairs w t s u f j l * (x j * x l))) =
      rs t (fun b => rs w (fun c => rs w (fun d => f c d * (x (s b+c) * x (u b+d))))) := by
  unfold pairs
  induction t with
  | zero =>
    simp only [rs_zero, Rat.zero_mul]
    exact rs_vanish fun _ _ => rs_vanish fun _ _ => rfl
  | succ t ih =>
    simp only [rs_succ, Rat.add_mul, rs_add]
    rw [ih (fun b hb => hs b (Nat.lt_succ_of_lt hb)) (fun b hb => hu b (Nat.lt_succ_of_lt hb))]
    congr 1
    have col (l : Nat) := block_eval (fun c => block w (u t) (f c) l)
      (fun j => x j * x l) (hs t (Nat.lt_succ_self t))
    rw [rs_swap n n]
    simp only [col]
    rw [rs_swap n w]
    exact rs_congr fun c _ =>
      block_eval (f c) (fun l => x (s t+c) * x l) (hu t (Nat.lt_succ_self t))

theorem pairs_support {w t j l : Nat} {s u : Nat → Nat} {f : Nat → Nat → Rat}
    (h : pairs w t s u f j l ≠ 0) :
    ∃ b, b < t ∧ (s b ≤ j ∧ j < s b+w) ∧ (u b ≤ l ∧ l < u b+w) := by
  apply Decidable.byContradiction
  intro absent
  apply h
  unfold pairs
  apply rs_vanish
  intro b hb
  by_cases hj : s b ≤ j ∧ j < s b+w
  · have hl : ¬ (u b ≤ l ∧ l < u b+w) := fun hl => absent ⟨b, hb, hj, hl⟩
    simp only [block, ite_eq_left hj, ite_eq_right hl]
  · exact ite_eq_right hj

#print axioms rs_vanish
#print axioms rs_split
#print axioms rs_swap
#print axioms block_eval
#print axioms pairs_eval
#print axioms pairs_support

end CCV.MixedTensor
