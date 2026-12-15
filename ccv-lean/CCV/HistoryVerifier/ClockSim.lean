import CCV.HistoryVerifier.ClockTick

namespace CCV.HistoryVerifier.Clock
open CCV.Replay

variable {g : Gen} {c d : g.Cfg} {r : List Unit} {U B w i : Nat} {b : Bool}

/-- Statement about the original machine only; neither the witness time
    nor an execution trace is kept by the clock. -/
def Within (g : Gen) (U : Nat) (c : g.Cfg) (i : Nat) (b : Bool) : Prop :=
  ∃ n, n ≤ i ∧ Run.iter g.step c n = some (g.stop (.lit b) []) ∧ Run.peak g.step g.cost c n ≤ U

theorem Within.run (h : Within g U c i b) : Run g.step g.cost U c (g.stop (.lit b) []) := by
  obtain ⟨_, _, hi, hb⟩ := h
  exact Run.of_iter hi hb

private theorem at_stop (hs : g.step c = none) (hc : g.cost c ≤ U) :
    reply g c = some b ↔ Within g U c i b := by
  rw [reply_iff]
  constructor
  · intro he; exact ⟨0, Nat.zero_le _, congrArg some he, hc⟩
  · intro h
    exact (Run.refl (step := g.step) hc).terminal_unique h.run hs rfl

private theorem within_step (hs : g.step c = some d) (hc : g.cost c ≤ U) :
    Within g U c (i + 1) b ↔ Within g U d i b := by
  constructor
  · rintro ⟨n, hn, ht, hp⟩
    cases n with
    | zero => cases Option.some.inj ht; cases hs
    | succ n =>
      simp only [Run.iter, Run.peak, hs] at ht hp
      exact ⟨n, Nat.le_of_succ_le_succ hn, ht, (Nat.max_le.mp hp).2⟩
  · rintro ⟨n, hn, ht, hp⟩
    exact ⟨n + 1, Nat.succ_le_succ hn, by simp [Run.iter, hs, ht],
      by simp only [Run.peak, hs]; exact Nat.max_le.mpr ⟨hc, hp⟩⟩

private theorem halted (hs : g.step c = none) (hr : g.cost c + r.length = U)
    (hb : U + w ≤ B) (i : Nat) :
    Run (step g) (cost g) B (.test c r (word w i)) (final g (reply g c)) := by
  obtain ⟨tag, out, he⟩ := Gen.step_none_iff.mp hs
  subst c
  exact .single rfl (by simp only [cost, length_word, hr, hb]) (Nat.zero_le _)

/-- Each complete tick either takes precisely one permitted step or rejects
    overflow. Underflow can never turn a pending halt into a rejection. -/
theorem simulate (hr : g.cost c + r.length = U) (hb : U + w ≤ B) (hi : i < 2 ^ w) :
    ∃ out, Run (step g) (cost g) B (.test c r (word w i)) (final g out) ∧
      ∀ b, out = some b ↔ Within g U c i b := by
  induction i generalizing c r with
  | zero =>
    cases hs : g.step c with
    | none => exact ⟨_, halted hs hr hb 0, fun _ => at_stop hs (by omega)⟩
    | some d =>
      refine ⟨none, expire hs (by omega), fun b => ⟨by simp, ?_⟩⟩
      rintro ⟨n, hn, ht, _⟩
      cases Nat.eq_zero_of_le_zero hn
      cases Option.some.inj ht
      cases hs
  | succ i ih =>
    cases hs : g.step c with
    | none => exact ⟨_, halted hs hr hb (i + 1), fun _ => at_stop hs (by omega)⟩
    | some d =>
      have t := tick (B := B) (r := r) hs hi (by omega)
      have a := adjust_spec hs hr
      cases ha : adjust g c r with
      | none =>
        rw [ha] at a
        change U < g.cost d at a
        refine ⟨none, t.trans (.single (by simp [step, hs, ha, final]) t.end_le
          (Nat.zero_le _)), fun b => ?_⟩
        rw [within_step hs (by omega)]
        exact ⟨by simp, fun h => False.elim (Nat.not_lt_of_ge h.run.start_le a)⟩
      | some s =>
        rw [ha] at a
        obtain ⟨out, run, ok⟩ := ih (c := d) (r := s) a (by omega)
        exact ⟨out, t.trans (.cons (by simp [step, hs, ha]) t.end_le run),
          fun b => (ok b).trans (within_step hs (by omega)).symm⟩

#print axioms Within.run
#print axioms simulate

end CCV.HistoryVerifier.Clock
