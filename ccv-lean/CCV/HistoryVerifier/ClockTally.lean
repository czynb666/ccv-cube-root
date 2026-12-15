import CCV.HistoryVerifier.ClockMachine
import CCV.Generator.CountBits

namespace CCV.HistoryVerifier.Clock
open CCV.Replay CCV.Generator.Count

/-- Arithmetic specification of the two carry phases. -/
private def inc : List Bool → List Bool
  | [] => [true]
  | false :: xs => true :: xs
  | true :: xs => false :: inc xs

private theorem inc_spec (xs : List Bool) :
    num (inc xs) = num xs + 1 ∧ ((inc xs).length = xs.length ∨
      ((inc xs).length = xs.length + 1 ∧ num xs + 1 = 2 ^ xs.length)) := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    cases b with
    | false => exact ⟨by simp [inc, num_cons, Nat.add_comm], .inl rfl⟩
    | true =>
      simp only [inc, num_cons, List.length_cons, Bool.toNat_false, Bool.toNat_true,
        Nat.pow_succ]
      obtain ⟨hv, he | ⟨he, ho⟩⟩ := ih
      · exact ⟨by omega, .inl (by omega)⟩
      · exact ⟨by omega, .inr ⟨by omega, by omega⟩⟩

private theorem inc_size {xs : List Bool} {n : Nat} (hn : num xs = n + 2)
    (hw : xs.length = sizeBits n) : (inc xs).length = sizeBits (n + 1) := by
  obtain ⟨he, hh⟩ := inc_spec xs
  have hu : n + 1 + 2 < 2 ^ (inc xs).length := by
    rw [show n + 1 + 2 = num (inc xs) by omega]
    exact (word_repr _).1
  have hl := (Nat.log2_lt (by omega)).mpr hu
  unfold sizeBits at hw ⊢
  rcases hh with h | ⟨h, ho⟩
  · have hlo := (Nat.le_log2 (n := n + 1 + 2) (by omega)).mpr
      (Nat.le_trans (Nat.log2_self_le (by omega : n + 2 ≠ 0)) (by omega))
    omega
  · have hlo : xs.length ≤ (n + 1 + 2).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
    omega

variable {g : Gen} {p addr rest : List Bool} {r : List Unit} {B : Nat}

private theorem reset_run (hi : List Bool) (lo : List Unit)
    (hb : r.length + hi.length + lo.length ≤ B) :
    Run (step g) (cost g) B (.reset p addr rest r hi lo)
      (.tally p addr rest r (block false lo.length hi)) := by
  induction lo generalizing hi with
  | nil => exact .single rfl hb hb
  | cons _ lo ih =>
    rw [List.length_cons, block_last]
    exact .cons rfl hb (ih (false :: hi) (by simp at *; omega))

private theorem carry_run (hi : List Bool) (lo : List Unit)
    (hb : r.length + hi.length + lo.length + 1 ≤ B) :
    Run (step g) (cost g) B (.carry p addr rest r hi lo)
      (.tally p addr rest r (block false lo.length (inc hi))) := by
  induction hi generalizing lo with
  | nil =>
    exact .cons rfl (Nat.le_of_succ_le hb) (reset_run [true] lo (by simp at *; omega))
  | cons b hi ih =>
    cases b with
    | false =>
      exact .cons rfl (Nat.le_of_succ_le hb) (reset_run (true :: hi) lo (Nat.le_of_succ_le hb))
    | true =>
      have h := ih (() :: lo) (by simp at *; omega)
      rw [List.length_cons, block_last] at h
      exact .cons rfl (Nat.le_of_succ_le hb) h

private theorem size_mono {n m : Nat} (h : n ≤ m) : sizeBits n ≤ sizeBits m := by
  apply Nat.succ_le_succ
  exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le (by omega)) (by omega))

/-- Scan a suffix after `n` symbols. The register holds `n+2` and grows
    exactly at powers of two, starting at two even on an empty tape. -/
theorem tally_run (rest : List Bool) (x : List Bool) (n : Nat) (hn : n + rest.length = p.length)
    (hx : num x = n + 2) (hw : x.length = sizeBits n)
    (hb : r.length + sizeBits p.length + sizeBits g.states + 3 ≤ B) :
    ∃ y, y.length = sizeBits p.length ∧
      Run (step g) (cost g) B (.tally p addr rest r x)
        (.seed p addr r [] y (List.replicate (sizeBits g.states + 3) true)) := by
  induction rest generalizing n x with
  | nil =>
    have he : x.length = sizeBits p.length := by simpa using hn ▸ hw
    exact ⟨x, he, .single rfl (by simp [cost]; omega) (by simp [cost]; omega)⟩
  | cons v rest ih =>
    rw [List.length_cons] at hn
    have hs := size_mono (show n ≤ p.length by omega)
    have hh := carry_run (g := g) (p := p) (addr := addr) (rest := rest) (r := r) (B := B)
      x [] (by simp; omega)
    obtain ⟨y, hy, h⟩ := ih (inc x) (n + 1) (by omega) (by rw [(inc_spec x).1]; omega)
      (inc_size hx hw)
    exact ⟨y, hy, .cons rfl hh.start_le (hh.trans h)⟩

#print axioms tally_run

end CCV.HistoryVerifier.Clock
