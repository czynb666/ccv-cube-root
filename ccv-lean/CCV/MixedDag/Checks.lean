import CCV.MixedDag.Layered

namespace CCV.MixedDag.Checks
open Sharing Series MixedSeries

/-- The unused diagonal 7 would change the result if the high tail from
    the first pass were fed back. The active diagonal must be counted once. -/
def sample (neg : Bool) : MixedSeries.System Int where
  u i := if i = 0 then -2 else 1
  A i j := if i = 1 ∧ j = 0 then 1 else 0
  Q i j k := if i = 1 ∧ j = 0 ∧ k = 0 then (if neg then -1 else 1)
    else if i = 1 ∧ j = 1 ∧ k = 1 then 7 else 0

theorem sample_bounds (neg : Bool) : Bounds 1 2 3 (sample neg) := by
  apply Bounds.of_bits
  · intro i _
    dsimp only [sample]
    split <;> decide
  · intro i _ j _
    dsimp only [sample]
    split <;> decide
  · intro i _ j _ k _
    dsimp only [sample]
    split <;> split <;> decide
  · intro r hr i hi
    change r < 2 at hr
    rcases show r = 0 ∨ r = 1 by omega with rfl | rfl <;>
      rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;>
      cases neg <;> decide +kernel

def readSecond (neg : Bool) := signedAt (graph 1 2 3) (tape 2 3 (sample neg)) 5 (outputs 1 2 3 1)

private theorem read_sample (neg : Bool) : readSecond neg = solve 1 2 (sample neg) 1 :=
  graph_eval (sample_bounds neg) (by decide)

theorem signed_samples : readSecond true = -5 ∧ readSecond false = 3 := by
  rw [read_sample, read_sample]
  decide +kernel

theorem empty_shape (m H : Nat) : (graph m 0 H).size = 3*H+6 ∧ solveD 0 H = 0 := by
  have hr : rounds (0+1) = 0 := by decide
  constructor
  · have hz : inputBits 0 H = 0 := by simp [inputBits, inputWords]
    rw [(graph_size m 0 H).2, solveN, hr, Nat.zero_mul, Nat.add_zero, hz, Nat.zero_add,
      workWidth, show 2^rounds 0 = 1 by decide, Nat.one_mul]
    omega
  · rw [solveD, hr, Nat.zero_mul]

#print axioms signed_samples
#print axioms empty_shape

end CCV.MixedDag.Checks
