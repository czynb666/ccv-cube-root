import CCV.BuildCursor.Post

namespace CCV.BuildCursor.Post
open IndexExpr

private theorem log_two_pow (t : Nat) : (2^t : Nat).log2 = t := by
  have hn := Nat.ne_of_gt (Nat.two_pow_pos t)
  have lo := (Nat.le_log2 hn).mpr (Nat.le_refl (2^t))
  have hi := (Nat.log2_lt hn).mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self t))
  omega

private theorem total_trim {f : Nat → Nat} {m n : Nat} (h : m ≤ n)
    (hz : ∀ k, m ≤ k → k < n → f k = 0) : total f n = total f m := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero h]
  | succ n ih =>
    by_cases e : m = n+1
    · rw [e]
    have le : m ≤ n := by omega
    rw [total, hz n le (Nat.lt_succ_self n), Nat.add_zero]
    exact ih le (fun k hk hkn => hz k hk (Nat.lt_succ_of_lt hkn))

-- Number of joins whose whole interval is among the first x leaves.
private def before (t x : Nat) :=
  total (fun k => if k = 2^k.log2 then x/(2*k) else 0) (2^t)

private theorem before_zero (x : Nat) : before 0 x = 0 := by
  simp [before, total]

-- Of all new child capacities in [2^t, 2^(t+1)), only 2^t contributes.
private theorem before_succ (t x : Nat) :
    before (t+1) x = before t x + x / 2^(t+1) := by
  let f := fun k : Nat => if k = 2^k.log2 then x/(2*k) else 0
  have trim : total f (2^(t+1)) = total f (2^t+1) := by
    apply total_trim (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self t))
    intro k lo hi
    have hl := (Nat.log2_lt (show k ≠ 0 by omega)).mpr hi
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ hl)
    exact ite_eq_right (show k ≠ 2^k.log2 by omega)
  change total f (2^(t+1)) = total f (2^t) + _
  rw [trim, total]
  dsimp only [f]
  rw [log_two_pow, ite_eq_left rfl, Nat.pow_succ, Nat.mul_comm (2^t) 2]

private theorem before_mono (t : Nat) {x y : Nat} (h : x ≤ y) : before t x ≤ before t y := by
  induction t with
  | zero => simp [before_zero]
  | succ t ih =>
    rw [before_succ, before_succ]
    exact Nat.add_le_add ih (Nat.div_le_div_right h)

private theorem before_shift (t x : Nat) : before t (x + 2^t) = before t x + (2^t-1) := by
  induction t generalizing x with
  | zero => simp [before_zero]
  | succ t ih =>
    have hp := Nat.two_pow_pos t
    have e : x + 2^(t+1) = x + 2^t + 2^t := by rw [Nat.pow_succ]; omega
    rw [before_succ, Nat.add_div_right x (Nat.two_pow_pos _), e, ih, ih, before_succ,
      Nat.pow_succ]
    omega

private theorem before_last (t : Nat) : before t (2^t-1) + t = 2^t-1 := by
  induction t with
  | zero => simp [before_zero]
  | succ t ih =>
    have hp := Nat.two_pow_pos t
    have e : 2^(t+1)-1 = 2^t-1 + 2^t := by rw [Nat.pow_succ]; omega
    have lt : 2^(t+1)-1 < 2^(t+1) := by have := Nat.two_pow_pos (t+1); omega
    rw [before_succ, Nat.div_eq_of_lt lt, e, before_shift]
    omega

private theorem pos_of_pow {u : Nat} (hu : u = 2^u.log2) : 0 < u := by
  rw [hu]
  exact Nat.two_pow_pos _

private theorem half_dvd {t u : Nat} (hu : u = 2^u.log2) (lt : u < 2^t) : 2*u ∣ 2^t := by
  have hl := (Nat.log2_lt (Nat.ne_of_gt (pos_of_pow hu))).mpr lt
  rw [show 2*u = 2^(u.log2+1) by rw [Nat.pow_succ, ← hu, Nat.mul_comm]]
  exact Nat.pow_dvd_pow 2 hl

private theorem rank_keep {t u a : Nat} (hb : a + 2*u ≤ 2^(t+1)) :
    rank (2^(t+1)) u a = rank (2^t) u a := by
  have := Nat.two_pow_pos (t+1)
  change before (t+1) (a+2*u-1) + u.log2 = before t (a+2*u-1) + u.log2
  rw [before_succ, Nat.div_eq_of_lt (show a+2*u-1 < 2^(t+1) by omega), Nat.add_zero]

private theorem rank_right {t u a : Nat} (hu : 0 < u) (hb : a + 2*u ≤ 2^t) :
    rank (2^(t+1)) u (a + 2^t) = rank (2^t) u a + (2^t-1) := by
  rw [rank_keep (by rw [Nat.pow_succ]; omega)]
  change before t (a+2^t+2*u-1) + u.log2 = before t (a+2*u-1) + u.log2 + (2^t-1)
  rw [show a+2^t+2*u-1 = a+2*u-1 + 2^t by omega, before_shift]
  omega

private theorem hit_lt {t j u a : Nat} (h : Hit (2^t) j u a) : j < 2^t-1 := by
  obtain ⟨hu, _, hb, rfl⟩ := h
  have hp := pos_of_pow hu
  have hl := (Nat.log2_lt (Nat.ne_of_gt hp)).mpr (show u < 2^t by omega)
  have hm := before_mono t (Nat.sub_le_sub_right hb 1)
  have := before_last t
  change before t (a+2*u-1) + u.log2 < 2^t-1
  omega

private theorem hit_root (t : Nat) : Hit (2^(t+1)) (2*(2^t-1)) (2^t) 0 := by
  have e : 0 + 2*2^t = 2^(t+1) := by rw [Nat.zero_add, Nat.pow_succ, Nat.mul_comm]
  refine ⟨by rw [log_two_pow], Nat.zero_mod _, Nat.le_of_eq e, ?_⟩
  change before (t+1) (0+2*2^t-1) + (2^t : Nat).log2 = _
  rw [e, log_two_pow]
  have last := before_last (t+1)
  have := Nat.two_pow_pos t
  omega

/-- Postorder partitions joins into the left subtree, right subtree and root. -/
theorem hit_succ_iff {t j u a : Nat} :
    Hit (2^(t+1)) j u a ↔
    (j < 2^t-1 ∧ Hit (2^t) j u a) ∨
    (2^t-1 ≤ j ∧ j < 2*(2^t-1) ∧ Hit (2^t) (j-(2^t-1)) u (a-2^t) ∧ 2^t ≤ a) ∨
    (j = 2*(2^t-1) ∧ u = 2^t ∧ a = 0) := by
  have hp := Nat.two_pow_pos t
  constructor
  · rintro ⟨hu, ha, hb, hj⟩
    have keep := rank_keep hb
    rw [Nat.pow_succ] at hb
    by_cases root : u = 2^t
    · have hz : a = 0 := by omega
      rw [root, hz] at hj
      exact .inr (.inr ⟨hj.symm.trans (hit_root t).2.2.2, root, hz⟩)
    have hd := half_dvd (t := t) hu (by omega)
    have da := Nat.dvd_of_mod_eq_zero ha
    by_cases left : a < 2^t
    · -- Both endpoints are aligned, so the interval cannot straddle the midpoint.
      have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt left) (Nat.dvd_sub hd da)
      have h : Hit (2^t) j u a := ⟨hu, ha, by omega, keep.symm.trans hj⟩
      exact .inl ⟨hit_lt h, h⟩
    · have lo := Nat.le_of_not_lt left
      have b : a-2^t + 2*u ≤ 2^t := by omega
      have e := rank_right (pos_of_pow hu) b
      rw [Nat.sub_add_cancel lo, hj] at e
      have h : Hit (2^t) (j-(2^t-1)) u (a-2^t) :=
        ⟨hu, Nat.mod_eq_zero_of_dvd (Nat.dvd_sub da hd), b, by omega⟩
      have := hit_lt h
      exact .inr (.inl ⟨by omega, by omega, h, lo⟩)
  · rintro (⟨_, hu, ha, hb, hj⟩ | ⟨lo, _, ⟨hu, ha, hb, hj⟩, hlow⟩ | ⟨rfl, rfl, rfl⟩)
    · have b : a+2*u ≤ 2^(t+1) := by rw [Nat.pow_succ]; omega
      exact ⟨hu, ha, b, (rank_keep b).trans hj⟩
    · have hd := half_dvd (t := t) hu (by omega)
      have da := Nat.dvd_add (Nat.dvd_of_mod_eq_zero ha) hd
      have e := rank_right (pos_of_pow hu) hb
      rw [Nat.sub_add_cancel hlow] at da e
      rw [hj, Nat.sub_add_cancel lo] at e
      exact ⟨hu, Nat.mod_eq_zero_of_dvd da, by rw [Nat.pow_succ]; omega, e⟩
    · exact hit_root t

/-- Every allocated join has an aligned interval. Height zero has no joins. -/
theorem hit_exists {t j : Nat} (hj : j < 2^t-1) : ∃ u a, Hit (2^t) j u a := by
  induction t generalizing j with
  | zero => simp at hj
  | succ t ih =>
    rw [Nat.pow_succ] at hj
    have := Nat.two_pow_pos t
    by_cases left : j < 2^t-1
    · obtain ⟨u, a, h⟩ := ih left
      exact ⟨u, a, hit_succ_iff.mpr (.inl ⟨left, h⟩)⟩
    by_cases right : j < 2*(2^t-1)
    · obtain ⟨u, a, h⟩ := ih (j := j-(2^t-1)) (by omega)
      refine ⟨u, a+2^t, hit_succ_iff.mpr (.inr (.inl ⟨by omega, right, ?_, by omega⟩))⟩
      rwa [Nat.add_sub_cancel]
    · rw [show j = 2*(2^t-1) by omega]
      exact ⟨2^t, 0, hit_root t⟩

#print axioms hit_succ_iff
#print axioms hit_exists

end CCV.BuildCursor.Post
