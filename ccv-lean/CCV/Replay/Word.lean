import CCV.Replay.ScanBits

namespace CCV.Replay

/-- A fixed-width address, with its low bit at the stack top. -/
def word : Nat → Nat → List Bool
  | 0, _ => []
  | w + 1, i => decide (i % 2 = 1) :: word w (i / 2)

@[simp] theorem length_word (w i : Nat) : (word w i).length = w := by
  induction w generalizing i with
  | zero => rfl
  | succ w ih => simp [word, ih]

theorem num_word {w i : Nat} (h : i < 2 ^ w) : num (word w i) = i := by
  induction w generalizing i with
  | zero =>
    rw [word, num_nil]
    change i < 1 at h
    omega
  | succ w ih =>
    rw [Nat.pow_succ] at h
    rw [word, num_cons, ih (show i / 2 < 2 ^ w by omega)]
    by_cases ho : i % 2 = 1 <;> simp [ho] <;> omega

theorem word_inj {w i j : Nat} (hi : i < 2 ^ w) (hj : j < 2 ^ w) :
    word w i = word w j ↔ i = j := by
  constructor
  · intro h
    simpa [num_word hi, num_word hj] using congrArg num h
  · exact congrArg (word w)

end CCV.Replay
