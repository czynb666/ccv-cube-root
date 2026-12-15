import CCV.HistoryVerifier.ClockMachine
import CCV.Generator.CountBits

namespace CCV.HistoryVerifier.Clock
open CCV.Replay CCV.Generator.Count

variable {g : Gen} {c d : g.Cfg} {r : List Unit} {B w i : Nat}

private theorem test_active (hs : g.step c = some d) (r : List Unit) (bits : List Bool) :
    step g (.test c r bits) = some (.borrow c r bits []) := by
  cases c with
  | active => rfl
  | stopped => cases hs

private theorem peel (k : Nat) (hi : List Bool) (lo : List Unit)
    (hb : g.cost c + r.length + k + hi.length + lo.length ≤ B) :
    Run (step g) (cost g) B (.borrow c r (block false k hi) lo)
      (.borrow c r hi (List.replicate k () ++ lo)) := by
  induction k generalizing lo with
  | zero => exact .refl hb
  | succ k ih =>
    rw [block_cons, List.replicate_succ', List.append_assoc, List.singleton_append]
    exact .cons rfl (by simp [cost]; omega) (ih (() :: lo) (by simp; omega))

private theorem refill (k : Nat) (hi : List Bool)
    (hb : g.cost c + r.length + k + hi.length ≤ B) :
    Run (step g) (cost g) B (.put c r hi (List.replicate k ()))
      (.put c r (block true k hi) []) := by
  induction k generalizing hi with
  | zero => exact .refl (by simpa [cost] using hb)
  | succ k ih =>
    rw [List.replicate_succ, block_last]
    exact .cons rfl (by simp [cost]; omega) (ih (true :: hi) (by simp; omega))

theorem expire (hs : g.step c = some d) (hb : g.cost c + r.length + w ≤ B) :
    Run (step g) (cost g) B (.test c r (word w 0)) (final g none) := by
  rw [word_zero]
  have h := peel (c := c) (r := r) (B := B) w [] [] (by simpa using hb)
  refine .cons (test_active hs _ _) h.start_le (h.trans ?_)
  exact .single rfl h.end_le (Nat.zero_le _)

theorem tick (hs : g.step c = some d) (hi : i + 1 < 2 ^ w)
    (hb : g.cost c + r.length + w ≤ B) :
    Run (step g) (cost g) B (.test c r (word w (i + 1))) (.put c r (word w i) []) := by
  obtain ⟨k, xs, hin, hout⟩ := borrow_shape hi
  have hw := congrArg List.length hin
  simp only [length_word, block_length, List.length_cons] at hw
  have h := peel (c := c) (r := r) (B := B) k (true :: xs) [] (by simp; omega)
  rw [List.append_nil] at h
  rw [hin, hout]
  refine .cons (test_active hs _ _) h.start_le (h.trans (.cons rfl h.end_le ?_))
  exact refill k (false :: xs) (by simp; omega)

#print axioms expire
#print axioms tick

end CCV.HistoryVerifier.Clock
