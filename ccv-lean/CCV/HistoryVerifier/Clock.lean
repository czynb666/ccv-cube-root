import CCV.HistoryVerifier.ClockQuery
import CCV.HistoryVerifier.ClockTapes

namespace CCV.HistoryVerifier.Clock
open CCV.Replay

variable {g : Gen} {params addr : List Bool} {U i j : Nat} {c : g.Cfg}

theorem query_eq_none_iff : query g params addr U = none ↔
    ∀ b, ¬ Run g.step g.cost U (g.start params none addr) (g.stop (.lit b) []) := by
  simp only [← query_eq_some_iff]
  cases query g params addr U <;> simp

theorem query_overflow (hi : Run.iter g.step (g.start params none addr) i = some c)
    (hc : U < g.cost c) : query g params addr U = none :=
  query_eq_none_iff.mpr fun _ r => Nat.not_lt_of_ge (r.cost_le_of_terminal rfl hi) hc

theorem query_oversize (h : U < addr.length) : query g params addr U = none :=
  query_overflow (i := 0) (c := g.start params none addr) rfl h

theorem query_repeat (hi : Run.iter g.step (g.start params none addr) i = some c)
    (hj : Run.iter g.step (g.start params none addr) j = some c) (hne : i ≠ j) :
    query g params addr U = none := by
  apply query_eq_none_iff.mpr
  intro b r
  obtain ⟨_, ht, _⟩ := r.to_iter
  exact hne (Run.no_repeat ht rfl hi hj)

theorem query_no_halt (h : ∀ n t, Run.iter g.step (g.start params none addr) n = some t →
    g.step t ≠ none) : query g params addr U = none := by
  apply query_eq_none_iff.mpr
  intro b r
  obtain ⟨_, ht, _⟩ := r.to_iter
  exact h _ _ ht rfl

theorem query_bad_reply {tag : Tag} {out : List Bool}
    (hi : Run.iter g.step (g.start params none addr) i = some (g.stop tag out))
    (bad : reply g (g.stop tag out) = none) : query g params addr U = none := by
  apply query_eq_none_iff.mpr
  intro b r
  obtain ⟨_, ht, _⟩ := r.to_iter
  have he := (Run.iter_terminal_unique hi ht rfl rfl).2
  rw [he] at bad
  cases bad

/-- The initialized timer and unary allowance are present at the same
    instant, so the tighter live bound is attained, even on rejected calls. -/
theorem query_peak (g : Gen) (params addr : List Bool) (U : Nat) :
    ∃ n, Run.iter (step g) (initial g params addr U) n = some (final g (query g params addr U)) ∧
      Run.peak (step g) (cost g) (initial g params addr U) n = U + width g params U := by
  obtain ⟨n, hn, hb⟩ := (query_run_tight g params addr U).to_iter
  obtain ⟨i, hi, _⟩ := (boot g params addr U).to_iter
  have hl := Run.le_peak (cost := cost g) (Run.iter_le_terminal hn (final_step _ _) hi) hi
  exact ⟨n, hn, Nat.le_antisymm hb (by simpa [cost] using hl)⟩

/-- Simultaneous peak, exact timer width, and historical work bits are all
    measured on the same actual execution, with no promise on the request. -/
theorem query_workspace (g : Gen) (params addr : List Bool) (U : Nat) :
    let s := initial g params addr U
    let w := width g params U
    ∃ n, Run.iter (step g) s n = some (final g (query g params addr U)) ∧
      Run.peak (step g) (cost g) s n = U + w ∧
      Run.peak (step g) Stack.timer.height s n = w ∧ workBits s n ≤ 10 * (U + w) + 10 := by
  intro s w
  obtain ⟨n, hn, hb⟩ := query_peak g params addr U
  refine ⟨n, hn, hb, Nat.le_antisymm ?_ ?_, ?_⟩
  · apply Run.peak_le_iff.mpr
    intro i hi t ht
    exact (invariant_iter ht).timer_le (Nat.le_trans (Run.le_peak hi ht) (Nat.le_of_eq hb))
  · obtain ⟨i, hi, _⟩ := (boot g params addr U).to_iter
    have hl := Run.le_peak (cost := Stack.timer.height) (Run.iter_le_terminal hn (final_step _ _) hi) hi
    change (word w (2 ^ w - 1)).length ≤ _ at hl
    rwa [length_word] at hl
  · have h := workBits_le (initial g params addr U) n
    rw [hb] at h
    exact h

#print axioms query_eq_none_iff
#print axioms query_overflow
#print axioms query_repeat
#print axioms query_no_halt
#print axioms query_bad_reply
#print axioms query_peak
#print axioms query_workspace

end CCV.HistoryVerifier.Clock
