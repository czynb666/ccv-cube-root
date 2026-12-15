import CCV.Variance.Basic

namespace CCV.Variance

variable {H J F : Nat → Nat} {u v a b : Nat}

theorem Run.history (h : Run H u v) : History H := by
  cases h with
  | start => exact ⟨rfl, fun _ => Nat.le_refl _, 0, fun _ => Nat.le_refl _⟩
  | step _ s => exact s.next

theorem History.of_max (h : History H) (f : History F)
    (e : ∀ i, J i = max (H i) (F i)) : History J := by
  constructor
  · rw [e, h.zero, f.zero]; rfl
  · intro i
    rw [e, e]
    exact Nat.max_le.mpr ⟨Nat.le_trans (h.mono _) (Nat.le_max_left _ _),
      Nat.le_trans (f.mono _) (Nat.le_max_right _ _)⟩
  · obtain ⟨x, hx⟩ := h.finite
    obtain ⟨y, hy⟩ := f.finite
    refine ⟨max x y, fun i => ?_⟩
    rw [e]
    exact Nat.max_le.mpr ⟨Nat.le_trans (hx _) (Nat.le_max_left _ _),
      Nat.le_trans (hy _) (Nat.le_max_right _ _)⟩

/-- At a new record the two neighboring records need not come from this table. -/
theorem Contact.of_max (e : ∀ i, J i = max (H i) (F i)) (avg : ∀ i, i * r F i ≤ F i) :
    Contact H J (fun i => r F i - r F (i+1)) := by
  have dom (i : Nat) : F i ≤ J i := by rw [e]; exact Nat.le_max_right _ _
  have at_record (i : Nat) (hi : H i < J i) : J i = F i ∧ r J i ≤ r F i := by
    have he : J i = F i := by
      rcases Nat.le_total (H i) (F i) with le | le
      · exact (e i).trans (Nat.max_eq_right le)
      · rw [e, Nat.max_eq_left le] at hi
        exact absurd hi (Nat.lt_irrefl _)
    refine ⟨he, ?_⟩
    rw [r, r, he]
    exact Nat.sub_le_sub_left (dom _) _
  constructor
  · intro i; rw [e]; exact Nat.le_max_left _ _
  · intro i _ hi
    obtain ⟨he, hr⟩ := at_record i hi
    have hnext : r F (i+1) ≤ r J (i+1) := by
      simp only [r, Nat.add_sub_cancel, he]
      exact Nat.sub_le_sub_right (dom _) _
    omega
  · intro i _ hi
    have hr := (at_record i hi).2
    exact Nat.le_trans (Nat.mul_le_mul_left i hr) (Nat.le_trans (avg i) (dom i))

theorem Step.of_max (h : History H) (f : History F) (e : ∀ i, J i = max (H i) (F i))
    (avg : ∀ i, i * r F i ≤ F i)
    (ha : ∀ k, cost H J (fun i => r F i - r F (i+1)) 1 k ≤ a)
    (hb : ∀ k, cost H J (fun i => r F i - r F (i+1)) 3 k ≤ b) : Step H J a b :=
  ⟨h.of_max f e, _, Contact.of_max e avg, ha, hb⟩

theorem Run.step_max (h : Run H u v) (f : History F) (e : ∀ i, J i = max (H i) (F i))
    (avg : ∀ i, i * r F i ≤ F i)
    (ha : ∀ k, cost H J (fun i => r F i - r F (i+1)) 1 k ≤ a)
    (hb : ∀ k, cost H J (fun i => r F i - r F (i+1)) 3 k ≤ b) : Run J (u+a) (v+b) :=
  h.step (Step.of_max h.history f e avg ha hb)

theorem Step.idle (h : History H) (a b : Nat) : Step H H a b := by
  have hz (p k : Nat) : cost H H (fun _ => 0) p k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      unfold cost at *
      rw [sum1, ih]
      simp [rise]
  refine ⟨h, fun _ => 0, ?_, fun k => ?_, fun k => ?_⟩
  · exact ⟨fun _ => Nat.le_refl _, fun i _ hi => absurd hi (Nat.lt_irrefl _),
      fun i _ hi => absurd hi (Nat.lt_irrefl _)⟩
  · rw [hz]; exact Nat.zero_le _
  · rw [hz]; exact Nat.zero_le _

theorem Run.weaken (h : Run H u v) (hu : u ≤ a) (hv : v ≤ b) : Run H a b := by
  have w := h.step (Step.idle h.history (a-u) (b-v))
  rwa [Nat.add_sub_of_le hu, Nat.add_sub_of_le hv] at w

#print axioms Contact.of_max
#print axioms Run.step_max
#print axioms Run.weaken

end CCV.Variance
