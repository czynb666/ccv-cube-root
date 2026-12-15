import Init

namespace CCV.Replay

/-- A finite segment of actual transitions, charging both endpoints. -/
inductive Run {α : Type} (step : α → Option α) (cost : α → Nat) (b : Nat) :
    α → α → Prop where
  | refl {s} (hs : cost s ≤ b) : Run step cost b s s
  | cons {s u t} (h : step s = some u) (hs : cost s ≤ b)
      (r : Run step cost b u t) : Run step cost b s t

namespace Run

variable {α β : Type} {step : α → Option α} {cost : α → Nat}
  {step' : β → Option β} {cost' : β → Nat} {b b' : Nat} {s t u : α}

theorem single (h : step s = some t) (hs : cost s ≤ b) (ht : cost t ≤ b) :
    Run step cost b s t := .cons h hs (.refl ht)

theorem start_le (r : Run step cost b s t) : cost s ≤ b := by
  cases r with
  | refl hs | cons _ hs _ => exact hs

theorem end_le (r : Run step cost b s t) : cost t ≤ b := by
  induction r with
  | refl hs => exact hs
  | cons _ _ _ ih => exact ih

theorem trans (r : Run step cost b s t) (r' : Run step cost b t u) :
    Run step cost b s u := by
  induction r with
  | refl => exact r'
  | cons h hs _ ih => exact .cons h hs (ih r')

/-- A caller may only simulate a subroutine on an invariant, for instance
    when both have the same read-only parameters. -/
theorem map_on (r : Run step cost b s t) (f : α → β) (P : α → Prop) (hp : P s)
    (hstep : ∀ a a', P a → step a = some a' → P a' ∧ step' (f a) = some (f a'))
    (hcost : ∀ a, P a → cost a ≤ b → cost' (f a) ≤ b') :
    Run step' cost' b' (f s) (f t) := by
  induction r with
  | refl hs => exact .refl (hcost _ hp hs)
  | cons h hs _ ih =>
    obtain ⟨hp', he⟩ := hstep _ _ hp h
    exact .cons he (hcost _ hp hs) (ih hp')

/-- Embed a subroutine, accounting for the caller's live state in `cost'`. -/
theorem map (r : Run step cost b s t) (f : α → β)
    (hstep : ∀ a a', step a = some a' → step' (f a) = some (f a'))
    (hcost : ∀ a, cost a ≤ b → cost' (f a) ≤ b') :
    Run step' cost' b' (f s) (f t) :=
  r.map_on f (fun _ => True) trivial (fun _ _ _ h => ⟨trivial, hstep _ _ h⟩)
    (fun a _ => hcost a)

theorem mono (r : Run step cost b s t) (h : b ≤ b') : Run step cost b' s t :=
  r.map id (fun _ _ he => he) (fun _ ha => Nat.le_trans ha h)

theorem trans_max (r : Run step cost b s t) (r' : Run step cost b' t u) :
    Run step cost (max b b') s u :=
  (r.mono (Nat.le_max_left _ _)).trans (r'.mono (Nat.le_max_right _ _))

/-- Execute exactly `n` transitions. Exceeding the stopping time yields `none`. -/
def iter (step : α → Option α) (s : α) : Nat → Option α
  | 0 => some s
  | n + 1 =>
    match step s with
    | none => none
    | some a => iter step a n

/-- Maximum measured cost up to time `n` or the first halt, whichever comes first. -/
def peak (step : α → Option α) (cost : α → Nat) (s : α) : Nat → Nat
  | 0 => cost s
  | n + 1 =>
    match step s with
    | none => cost s
    | some a => max (cost s) (peak step cost a n)

variable {n m i : Nat}

theorem peak_attained (step : α → Option α) (cost : α → Nat) (s : α) (n : Nat) :
    ∃ i, i ≤ n ∧ ∃ a, iter step s i = some a ∧ cost a = peak step cost s n := by
  induction n generalizing s with
  | zero => exact ⟨0, Nat.le_refl _, s, rfl, rfl⟩
  | succ n ih =>
    cases h : step s with
    | none => exact ⟨0, Nat.zero_le _, s, rfl, by simp [peak, h]⟩
    | some a =>
      cases Nat.le_total (peak step cost a n) (cost s) with
      | inl hs => exact ⟨0, Nat.zero_le _, s, rfl, by simp [peak, h, Nat.max_eq_left hs]⟩
      | inr ha =>
        obtain ⟨i, hi, x, hx, he⟩ := ih a
        exact ⟨i + 1, Nat.succ_le_succ hi, x, by simp [iter, h, hx],
          by simp [peak, h, Nat.max_eq_right ha, he]⟩

theorem le_peak (hi : i ≤ n) (h : iter step s i = some t) :
    cost t ≤ peak step cost s n := by
  induction n generalizing s i with
  | zero =>
    have : i = 0 := Nat.eq_zero_of_le_zero hi
    subst i
    cases Option.some.inj h
    exact Nat.le_refl _
  | succ n ih =>
    cases i with
    | zero =>
      cases Option.some.inj h
      cases hs : step t with
      | none => simp [peak, hs]
      | some a =>
        simp only [peak, hs]
        exact Nat.le_max_left _ _
    | succ i =>
      cases hs : step s with
      | none => simp [iter, hs] at h
      | some a =>
        simp only [iter, hs] at h
        simp only [peak, hs]
        exact Nat.le_trans (ih (s := a) (Nat.le_of_succ_le_succ hi) h) (Nat.le_max_right _ _)

theorem peak_le_iff : peak step cost s n ≤ b ↔
    ∀ i, i ≤ n → ∀ a, iter step s i = some a → cost a ≤ b := by
  constructor
  · exact fun hb _ hi _ h => Nat.le_trans (le_peak hi h) hb
  · intro h
    obtain ⟨i, hi, a, ha, he⟩ := peak_attained step cost s n
    rw [← he]
    exact h i hi a ha

theorem to_iter (r : Run step cost b s t) :
    ∃ n, iter step s n = some t ∧ peak step cost s n ≤ b := by
  induction r with
  | refl hs => exact ⟨0, rfl, hs⟩
  | cons h hs _ ih =>
    obtain ⟨n, hn, hb⟩ := ih
    refine ⟨n + 1, by simp [iter, h, hn], ?_⟩
    simp only [peak, h]
    exact Nat.max_le.mpr ⟨hs, hb⟩

theorem of_iter (h : iter step s n = some t) (hb : peak step cost s n ≤ b) :
    Run step cost b s t := by
  induction n generalizing s with
  | zero =>
    cases Option.some.inj h
    exact .refl hb
  | succ n ih =>
    cases hs : step s with
    | none => simp [iter, hs] at h
    | some a =>
      simp only [iter, hs] at h
      simp only [peak, hs] at hb
      obtain ⟨h₁, h₂⟩ := Nat.max_le.mp hb
      exact .cons hs h₁ (ih h h₂)

theorem iff_iter : Run step cost b s t ↔
    ∃ n, iter step s n = some t ∧ peak step cost s n ≤ b :=
  ⟨to_iter, fun ⟨_, h, hb⟩ => of_iter h hb⟩

theorem iter_add (h : iter step s n = some t) (m : Nat) :
    iter step s (n + m) = iter step t m := by
  induction n generalizing s with
  | zero =>
    cases Option.some.inj h
    rw [Nat.zero_add]
  | succ n ih =>
    cases hs : step s with
    | none => simp [iter, hs] at h
    | some a =>
      simp only [iter, hs] at h
      simp only [Nat.succ_add, iter, hs]
      exact ih h

/-- The joining state is charged in both segments, but just once in the maximum. -/
theorem peak_add (h : iter step s n = some t) (m : Nat) :
    peak step cost s (n + m) = max (peak step cost s n) (peak step cost t m) := by
  induction n generalizing s with
  | zero =>
    cases Option.some.inj h
    rw [Nat.zero_add, peak]
    exact (Nat.max_eq_right (le_peak (step := step) (cost := cost) (s := t)
      (t := t) (Nat.zero_le m) rfl)).symm
  | succ n ih =>
    cases hs : step s with
    | none => simp [iter, hs] at h
    | some a =>
      simp only [iter, hs] at h
      simp only [Nat.succ_add, peak, hs]
      rw [ih h, Nat.max_assoc]

theorem iter_after (h : iter step s n = some t) (ht : step t = none) (lt : n < m) :
    iter step s m = none := by
  have e : m = n + ((m - (n + 1)) + 1) := by omega
  rw [e, iter_add h, iter, ht]

theorem iter_le_terminal (h : iter step s n = some t) (ht : step t = none)
    (h' : iter step s m = some u) : m ≤ n := by
  apply Nat.le_of_not_lt
  intro lt
  rw [iter_after h ht lt] at h'
  contradiction

theorem iter_terminal_unique (h : iter step s n = some t) (h' : iter step s m = some u)
    (ht : step t = none) (hu : step u = none) : n = m ∧ t = u := by
  have e := Nat.le_antisymm (iter_le_terminal h' hu h) (iter_le_terminal h ht h')
  subst m
  exact ⟨rfl, Option.some.inj (h.symm.trans h')⟩

theorem terminal_unique {other : α → Nat} (r : Run step cost b s t)
    (r' : Run step other b' s u) (ht : step t = none) (hu : step u = none) : t = u := by
  obtain ⟨_, h, _⟩ := r.to_iter
  obtain ⟨_, h', _⟩ := r'.to_iter
  exact (iter_terminal_unique h h' ht hu).2

/-- For a terminating computation the measured peak is the least valid budget. -/
theorem terminal_iff (h : iter step s n = some t) (ht : step t = none) :
    Run step cost b s t ↔ peak step cost s n ≤ b := by
  refine ⟨fun r => ?_, of_iter h⟩
  obtain ⟨m, h', hb⟩ := r.to_iter
  rw [(iter_terminal_unique h h' ht ht).1]
  exact hb

theorem cost_le_of_terminal (r : Run step cost b s t) (ht : step t = none)
    (h : iter step s m = some u) : cost u ≤ b := by
  obtain ⟨_, hn, hb⟩ := r.to_iter
  exact Nat.le_trans (le_peak (iter_le_terminal hn ht h) h) hb

/-- Two visits to the same configuration would give two stopping times from it. -/
theorem no_repeat (h : iter step s n = some t) (ht : step t = none)
    (hi : iter step s i = some u) (hm : iter step s m = some u) : i = m := by
  have li := iter_le_terminal h ht hi
  have lm := iter_le_terminal h ht hm
  have tail : ∀ {k}, iter step s k = some u → k ≤ n → iter step u (n - k) = some t := by
    intro k hk lk
    rw [← iter_add hk, Nat.add_sub_of_le lk]
    exact h
  have e := (iter_terminal_unique (tail hi li) (tail hm lm) ht ht).1
  omega

/-- Any list covering the trajectory contains at least `n + 1` entries.
    Removing the initial configuration leaves a cover of the suffix. -/
theorem terminal_lt_length (h : iter step s n = some t) (ht : step t = none)
    (xs : List α) (cover : ∀ i a, iter step s i = some a → a ∈ xs) : n < xs.length := by
  induction n generalizing s xs with
  | zero =>
    have hs := cover 0 s rfl
    cases xs <;> simp_all
  | succ n ih =>
    cases hs : step s with
    | none => simp [iter, hs] at h
    | some a =>
      have tail : iter step a n = some t := by simpa [iter, hs] using h
      obtain ⟨ys, zs, rfl⟩ := List.append_of_mem (cover 0 s rfl)
      have sub : ∀ i x, iter step a i = some x → x ∈ ys ++ zs := by
        intro i x hx
        have hx' : iter step s (i + 1) = some x := by simp [iter, hs, hx]
        have ne : x ≠ s := by
          intro e
          subst x
          exact Nat.succ_ne_zero i (no_repeat h ht hx' (i := i + 1) (m := 0) rfl)
        simpa [ne] using cover (i + 1) x hx'
      have lt := ih (s := a) (xs := ys ++ zs) tail sub
      simp only [List.length_append, List.length_cons] at lt ⊢
      omega

/-- A finite cover of budget-feasible configurations gives a valid clock.
    The list is used only in the proof, not as an input to `step` or `iter`. -/
theorem terminal_clock (r : Run step cost b s t) (ht : step t = none) (xs : List α)
    (cover : ∀ a, cost a ≤ b → a ∈ xs) :
    ∃ n, n < xs.length ∧ iter step s n = some t ∧ peak step cost s n ≤ b := by
  obtain ⟨n, h, hb⟩ := r.to_iter
  exact ⟨n, terminal_lt_length h ht xs (fun _ a ha => cover a (r.cost_le_of_terminal ht ha)),
    h, hb⟩

#print axioms trans_max
#print axioms map_on
#print axioms map
#print axioms peak_attained
#print axioms peak_le_iff
#print axioms iff_iter
#print axioms peak_add
#print axioms iter_terminal_unique
#print axioms terminal_unique
#print axioms terminal_iff
#print axioms cost_le_of_terminal
#print axioms no_repeat
#print axioms terminal_clock

end Run

end CCV.Replay
