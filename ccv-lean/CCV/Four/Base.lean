import Init

namespace CCV.Four

variable {n : Nat}

def sumOn (w : Fin n → Rat) : List (Fin n) → Rat
  | [] => 0
  | i :: is => w i + sumOn w is

def sum (w : Fin n → Rat) : Rat := sumOn w (List.finRange n)

def mass (w : Fin n → Rat) : Rat := sum w

def delta (w : Fin n → Rat) : Rat := (mass w * mass w - sum (fun i => w i * w i)) / 2

def r (w : Fin n → Rat) (i : Fin n) : Rat := mass w - w i

def peak (f : Fin n → Rat) : List (Fin n) → Rat
  | [] => 0
  | i :: is => let u := peak f is; if u ≤ f i then f i else u

def a (w : Fin n → Rat) : Rat := peak (r w) (List.finRange n)

def b (w : Fin n → Rat) : Rat := delta w / a w

def plus (w v : Fin n → Rat) (i : Fin n) : Rat := w i + v i

def scale (x : Rat) (w : Fin n → Rat) (i : Fin n) : Rat := x * w i

def spike (i : Fin n) (x : Rat) (j : Fin n) : Rat := if j = i then x else 0

structure Full (w : Fin n → Rat) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  delta_pos : 0 < delta w

theorem sum_add (w v : Fin n → Rat) : sum (fun i => w i + v i) = sum w + sum v := by
  unfold sum
  induction List.finRange n with
  | nil => simp only [sumOn, Rat.add_zero]
  | cons i is ih => simp only [sumOn, ih]; grind

theorem sum_sub (w v : Fin n → Rat) : sum (fun i => w i - v i) = sum w - sum v := by
  unfold sum
  induction List.finRange n with
  | nil => simp only [sumOn]; grind
  | cons i is ih => simp only [sumOn, ih]; grind

theorem sum_mul (x : Rat) (w : Fin n → Rat) : sum (fun i => x * w i) = x * sum w := by
  unfold sum
  induction List.finRange n with
  | nil => simp only [sumOn, Rat.mul_zero]
  | cons i is ih => simp only [sumOn, ih, Rat.mul_add]

theorem sum_const (n : Nat) (x : Rat) : sum (fun _ : Fin n => x) = (n : Rat) * x := by
  suffices ∀ is : List (Fin n), sumOn (fun _ => x) is = (is.length : Rat) * x by
    simpa only [List.length_finRange, sum] using this (List.finRange n)
  intro is
  induction is with
  | nil => simp [sumOn]
  | cons i is ih => rw [sumOn, ih, List.length_cons, Rat.natCast_add]; grind

private theorem spike_absent (i : Fin n) (x : Rat) {is : List (Fin n)} (h : i ∉ is) :
    sumOn (spike i x) is = 0 := by
  induction is with
  | nil => rfl
  | cons j js ih =>
    have hji : j ≠ i := by intro e; exact h (e ▸ List.mem_cons_self ..)
    rw [sumOn, ih (fun he => h (List.mem_cons_of_mem _ he)), spike, ite_eq_right hji, Rat.zero_add]

theorem sum_spike (i : Fin n) (x : Rat) : sum (spike i x) = x := by
  have hm := List.mem_finRange i
  have hn := List.nodup_finRange n
  unfold sum
  generalize List.finRange n = is at *
  induction is with
  | nil => contradiction
  | cons j js ih =>
    obtain ⟨hn, hjs⟩ := List.nodup_cons.mp hn
    by_cases h : j = i
    · subst j; rw [sumOn, spike_absent i x hn, spike, ite_eq_left rfl, Rat.add_zero]
    · rw [sumOn, spike, ite_eq_right h, Rat.zero_add]
      exact ih (List.mem_cons.mp hm |>.resolve_left (Ne.symm h)) hjs

theorem sum_mono {w v : Fin n → Rat} (h : ∀ i, w i ≤ v i) : sum w ≤ sum v := by
  unfold sum
  induction List.finRange n with
  | nil => exact Rat.le_refl
  | cons i is ih =>
    rw [sumOn, sumOn]
    exact Rat.le_trans (Rat.add_le_add_right.mpr (h i)) (Rat.add_le_add_left.mpr ih)

theorem sum_nonneg {w : Fin n → Rat} (h : ∀ i, 0 ≤ w i) : 0 ≤ sum w := by
  simpa only [sum_const, Rat.mul_zero] using sum_mono (w := fun _ => 0) h

theorem le_mass {w : Fin n → Rat} (h : ∀ i, 0 ≤ w i) (i : Fin n) : w i ≤ mass w := by
  have hs : sum (spike i (w i)) ≤ sum w := by
    apply sum_mono
    intro j
    by_cases e : j = i
    · subst j; rw [spike, ite_eq_left rfl]; exact Rat.le_refl
    · rw [spike, ite_eq_right e]; exact h j
  rwa [sum_spike] at hs

theorem mass_plus (w v : Fin n → Rat) : mass (plus w v) = mass w + mass v := sum_add w v

theorem mass_scale (x : Rat) (w : Fin n → Rat) : mass (scale x w) = x * mass w := sum_mul x w

theorem mass_spike (i : Fin n) (x : Rat) : mass (spike i x) = x := sum_spike i x

theorem r_plus (w v : Fin n → Rat) (i : Fin n) : r (plus w v) i = r w i + r v i := by
  rw [r, mass_plus, plus, r, r]; grind

theorem r_scale (x : Rat) (w : Fin n → Rat) (i : Fin n) : r (scale x w) i = x * r w i := by
  rw [r, mass_scale, scale, r]; grind

theorem le_peak (f : Fin n → Rat) (i : Fin n) {is : List (Fin n)} (hi : i ∈ is) :
    f i ≤ peak f is := by
  induction is with
  | nil => contradiction
  | cons j js ih =>
    simp only [peak]
    rcases List.mem_cons.mp hi with e | h
    · subst j; split <;> grind
    · have := ih h; split <;> grind

theorem peak_le {f : Fin n → Rat} {x : Rat} (hx : 0 ≤ x) (h : ∀ i, f i ≤ x)
    (is : List (Fin n)) : peak f is ≤ x := by
  induction is with
  | nil => exact hx
  | cons i is ih => simp only [peak]; split; exact h i; exact ih

theorem peak_mem {f : Fin n → Rat} {is : List (Fin n)} (hp : 0 < peak f is) :
    ∃ i, f i = peak f is := by
  induction is with
  | nil => simp only [peak] at hp; grind
  | cons i is ih =>
    simp only [peak] at hp ⊢
    split <;> rename_i h
    · exact ⟨i, rfl⟩
    · rw [ite_eq_right h] at hp; exact ih hp

theorem r_le_a (w : Fin n → Rat) (i : Fin n) : r w i ≤ a w :=
  le_peak (r w) i (List.mem_finRange i)

theorem a_le {w : Fin n → Rat} {x : Rat} (hx : 0 ≤ x) (h : ∀ i, r w i ≤ x) : a w ≤ x :=
  peak_le hx h _

end CCV.Four
