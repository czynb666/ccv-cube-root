import CCV.Replay.Drive
import CCV.Replay.Finite

namespace CCV.Replay

/-- A single uniform size parameter, with canonical padding and no advice.
    Other fixed formats can use `Implements` with their own size encoder. -/
def sizeBits (n : Nat) : Nat := (n + 2).log2 + 1

def parameter (n : Nat) : List Bool := word (sizeBits n) n

theorem parameter_value (n : Nat) : num (parameter n) = n :=
  num_word (Nat.lt_trans (Nat.lt_add_of_pos_right (by decide : 0 < 2)) Nat.lt_log2_self)

theorem polynomial_fit (n k : Nat) : (n + 2) ^ k ≤ 2 ^ (k * sizeBits n) := by
  rw [Nat.mul_comm k, Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) k

/-- `g`, `k`, and `c` are fixed outside the quantifier over sizes. Only
    valid gate queries are specified. The input data never reach `g`. -/
structure LogUniform (g : Gen) (family : Nat → Dag) (k c : Nat) : Prop where
  gates : ∀ n, (family n).size ≤ (n + 2) ^ k
  inputs : ∀ n, (family n).inputs ≤ (n + 2) ^ k
  generate : ∀ n, g.Realizes (parameter n) (family n) (k * sizeBits n) (c * sizeBits n)

variable {g : Gen} {p : List Bool} {d : Dag} {w space i : Nat}

/-- Same execution witnesses the value, the simultaneous peak, and the sum
    of historical tape maxima. A depth or rank upper bound suffices. -/
theorem Implements.bounded (h : Implements g p d w space) (x : List Bool) (hi : i < d.size)
    {D : Nat} (hd : d.depth i ≤ D) :
    let s := initial g (word w i)
    let b := 4 * D + (w + space)
    ∃ t, Run.iter (step p x) s t = some (final g (word w i) (d.eval x i)) ∧
      Run.peak (step p x) cost s t ≤ b ∧ workBits p x s t ≤ 9 * b + 16 := by
  intro s b
  obtain ⟨t, ht, hb⟩ := h.execute x hi
  have hpeak : Run.peak (step p x) cost s t ≤ b := by unfold s b; omega
  exact ⟨t, ht, hpeak, Nat.le_trans (workBits_le _ _ _ _) (by omega)⟩

namespace LogUniform

variable {family : Nat → Dag} {k c : Nat}

theorem implements (h : LogUniform g family k c) (n : Nat) :
    Implements g (parameter n) (family n) (k * sizeBits n) (c * sizeBits n) :=
  ⟨Nat.le_trans (h.gates n) (polynomial_fit n k),
   Nat.le_trans (h.inputs n) (polynomial_fit n k), h.generate n⟩

theorem solve_eq (h : LogUniform g family k c) (n : Nat) (x : List Bool)
    (hi : i < (family n).size) :
    solve g (parameter n) x (word (k * sizeBits n) i) ((h.implements n).terminates x hi) =
      some ((family n).eval x i) := (h.implements n).solve_eq x hi

/-- The additive logarithmic term includes all short registers. No factor
    proportional to the gate-address length multiplies the depth. -/
theorem evaluate (h : LogUniform g family k c) (n : Nat) (x : List Bool)
    (hi : i < (family n).size) {D : Nat} (hd : (family n).depth i ≤ D) :
    let p := parameter n
    let root := word (k * sizeBits n) i
    let s := initial g root
    let b := 4 * D + (k + c) * sizeBits n
    ∃ t, Run.iter (step p x) s t = some (final g root ((family n).eval x i)) ∧
      Run.peak (step p x) cost s t ≤ b ∧ workBits p x s t ≤ 9 * b + 16 := by
  rw [Nat.add_mul]
  exact (h.implements n).bounded x hi hd

end LogUniform

#print axioms polynomial_fit
#print axioms Implements.bounded
#print axioms LogUniform.solve_eq
#print axioms LogUniform.evaluate

end CCV.Replay
