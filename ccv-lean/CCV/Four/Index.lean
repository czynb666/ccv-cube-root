import CCV.Four.Cone
import CCV.Capacity.Products
import CCV.Model.CheckingTable

namespace CCV.Four

variable {n : Nat} {w : Fin n → Rat}

theorem elem_one_map (w : Fin n → Rat) (is : List (Fin n)) :
    Capacity.elem 1 (is.map w) = sumOn w is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons, Capacity.elem, Capacity.elem, ih, sumOn, Rat.mul_one, Rat.add_comm]

private theorem pairs_double (w : Fin n → Rat) (is : List (Fin n)) :
    Capacity.elem 2 (is.map w) * 2 =
      sumOn w is * sumOn w is - sumOn (fun i => w i * w i) is := by
  induction is with
  | nil => simp only [List.map_nil, Capacity.elem, sumOn]; grind
  | cons i is ih =>
    rw [List.map_cons, Capacity.elem, elem_one_map, sumOn, sumOn]
    grind

/-- Each unordered pair of distinct positions occurs once in the second elementary sum. -/
theorem delta_pairs (w : Fin n → Rat) :
    delta w = Capacity.elem 2 ((List.finRange n).map w) := by
  have h := delta_double w
  unfold mass sum at h
  rw [← pairs_double] at h
  grind

theorem sum_swap (g : Fin n → Fin n → Rat) :
    sum (fun i => sum (g i)) = sum (fun j => sum (fun i => g i j)) := by
  suffices ∀ is : List (Fin n),
      sumOn (fun i => sum (g i)) is = sum (fun j => sumOn (fun i => g i j) is) from
    this (List.finRange n)
  intro is
  induction is with
  | nil => simp only [sumOn, sum_const, Rat.mul_zero]
  | cons i is ih => simp only [sumOn, ih, sum_add]

/-- Push weights in the direction of the label map, without an inverse oracle. -/
def push (f : Fin n → Fin n) (w : Fin n → Rat) (j : Fin n) : Rat :=
  sum fun i => spike (f i) (w i) j

theorem mass_push (f : Fin n → Fin n) (w : Fin n → Rat) : mass (push f w) = mass w := by
  have e := sum_swap (fun i => spike (f i) (w i))
  simp only [sum_spike] at e
  exact e.symm

variable {f : Fin n → Fin n}

theorem push_apply (hf : Function.Injective f) (w : Fin n → Rat) (i : Fin n) :
    push f w (f i) = w i := by
  have e : (fun j => spike (f j) (w j) (f i)) = spike i (w i) := by
    funext j
    by_cases h : j = i
    · subst j; simp [spike]
    · have h' : f i ≠ f j := fun he => h (hf he).symm
      simp [spike, h, h']
  rw [push, e, sum_spike]

theorem delta_push (hf : Model.AtomPermutation f) (w : Fin n → Rat) :
    delta (push f w) = delta w := by
  have e : (fun j => push f w j * push f w j) = push f (fun i => w i * w i) := by
    funext j
    obtain ⟨i, rfl⟩ := hf.2 j
    simp only [push_apply hf.1]
  rw [delta, mass_push, e, delta]
  have h := mass_push f (fun i => w i * w i)
  unfold mass at h
  rw [h]

theorem Full.relabel (hw : Full w) (hf : Model.AtomPermutation f) : Full (push f w) := by
  constructor
  · intro i
    obtain ⟨j, rfl⟩ := hf.2 i
    rw [push_apply hf.1]; exact hw.nonneg j
  · rw [delta_push hf]; exact hw.delta_pos

theorem r_push (hf : Function.Injective f) (w : Fin n → Rat) (i : Fin n) :
    r (push f w) (f i) = r w i := by rw [r, mass_push, push_apply hf, r]

theorem a_push (hw : Full w) (hf : Model.AtomPermutation f) : a (push f w) = a w := by
  have h : a (push f w) ≤ a w := by
    apply a_le (Rat.le_of_lt hw.a_pos)
    intro j
    obtain ⟨i, rfl⟩ := hf.2 j
    rw [r_push hf.1]; exact r_le_a w i
  obtain ⟨i, hi⟩ := hw.exists_max
  have k := r_le_a (push f w) (f i)
  rw [r_push hf.1, hi] at k
  grind

theorem relabel_slots (hw : Full w) (hf : ((List.finRange n).map f).Nodup) :
    Full (push f w) ∧ a (push f w) = a w ∧ b (push f w) = b w := by
  have hp := (Model.atomTable_nodup_iff f).mp hf
  exact ⟨hw.relabel hp, a_push hw hp, by rw [b, delta_push hp, a_push hw hp, b]⟩

#print axioms delta_pairs
#print axioms relabel_slots

end CCV.Four
