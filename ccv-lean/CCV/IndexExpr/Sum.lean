import CCV.IndexExpr.Syntax

namespace CCV.IndexExpr
open Registers

variable {d n w : Nat}

/-- Save the count before clearing the accumulator. The body sees the
    decremented index in `a` and returns the corresponding summand in `b`. -/
def sumCode (j a b : Fin d) (body : Stmt d) : Stmt d :=
  .seq (.set a (.reg j)) (.seq (.set j .zero)
    (.down a (.seq body (.add j (.reg j) (.reg b) false))))

/-- Moving one summand from the remaining prefix to the accumulator preserves
    the total, so each new accumulator is bounded by the same strict bound. -/
theorem SumLoop.add_bound (f : Nat → Nat) {x i m B : Nat}
    (h : x + total f (i+1) = total f m) (hf : total f m < B) :
    x + f i + total f i = total f m ∧ x + f i < B := by
  rw [total, Nat.add_comm (total f i), ← Nat.add_assoc] at h
  rw [← h] at hf
  exact ⟨h, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hf⟩

theorem sumCode_runs {j a b : Fin d} {s : Bank d} {body : Stmt d} (f : Nat → Nat)
    (hja : j < a) (hab : a < b) (hx : s j < 2^w) (hf : total f (s j) < 2^w)
    (step : ∀ u : Bank d, (∀ i, i < j → u i = s i) → u a < s j →
      ∃ t, Runs n w body u t ∧ t b = f (u a) ∧ ∀ i, i < b → t i = u i) :
    ∃ t, Runs n w (sumCode j a b body) s t ∧ t j = total f (s j) ∧ ∀ i, i < j → t i = s i := by
  have hne := Fin.ne_of_lt hja
  have hjb := Fin.lt_trans hja hab
  let P := fun u : Bank d => u a ≤ s j ∧ u j + total f (u a) = total f (s j) ∧
    ∀ i, i < j → u i = s i
  have init : P (put (put s a (s j)) j 0) := by
    simp only [P, put_away hne.symm, put_at, Nat.zero_add, Nat.le_refl, true_and]
    intro i hi
    rw [put_away (Fin.ne_of_lt hi), put_away (Fin.ne_of_lt (Fin.lt_trans hi hja))]
  let tick : Stmt d := .seq (.dec a) (.seq body (.add j (.reg j) (.reg b) false))
  have advance (u : Bank d) (hu : P u) (hp : 0 < u a) :
      ∃ v, Runs n w tick u v ∧ P v ∧ v a < u a := by
    obtain ⟨hcnt, hsum, hframe⟩ := hu
    let k := u a - 1
    let r := put u a k
    have hk : k + 1 = u a := Nat.sub_add_cancel hp
    have hdec : k < u a := Nat.le_of_eq hk
    have hindex := Nat.lt_of_lt_of_le hdec hcnt
    have hr : r a = k := put_at _ _ _
    have low (i : Fin d) (hi : i < j) : r i = s i :=
      (put_away (Fin.ne_of_lt (Fin.lt_trans hi hja)) u k).trans (hframe i hi)
    obtain ⟨t, ht, hb, keep⟩ := step r low (by rw [hr]; exact hindex)
    have ha : t a = k := (keep a hab).trans hr
    have hj : t j = u j := (keep j hjb).trans (put_away hne u k)
    rw [hr] at hb
    obtain ⟨hsum', hfit⟩ := SumLoop.add_bound f (i := k) (x := u j)
      (by rw [hk]; exact hsum) hf
    rw [← hj, ← hb] at hsum' hfit
    have next : put t j (t j + t b) a = k := (put_away hne.symm _ _).trans ha
    refine ⟨put t j (t j + t b), .seq (.dec a u) (.seq ht (.add hfit)), ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [next]; exact Nat.le_of_lt hindex
    · rw [put_at, next]; exact hsum'
    · intro i hi
      rw [put_away (Fin.ne_of_lt hi), keep i (Fin.lt_trans hi hjb), low i hi]
    · rw [next]; exact hdec
  obtain ⟨t, ht, ⟨_, heq, hframe⟩, hstop⟩ :=
    Runs.variant (n := n) (w := w) (x := .zero) (y := .reg a) (a := tick)
      P (fun u => u a) init advance
  change t a ≤ 0 at hstop
  rw [Nat.eq_zero_of_le_zero hstop, total, Nat.add_zero] at heq
  exact ⟨t, .seq (.set a hx) (.seq (.set j (Nat.two_pow_pos w)) ht), heq, hframe⟩

#print axioms SumLoop.add_bound
#print axioms sumCode_runs

end CCV.IndexExpr
