import CCV.Sharing.BackendDag
import CCV.Sharing.Rules
import CCV.Replay.GenCore

namespace CCV.Sharing
open Replay

variable {α β : Type} {g : Gen} {params : List Bool} {b m n k w space : Nat}

theorem extend_decode {d : Dag} {r : Pack α} (hs : Safe d.size r)
    {i : Nat} (hi : i < (extend d r).size) :
    (extend d r).gate i = if i < d.size then d.gate i else r.gate (i - d.size) := by
  split
  · exact extend_gate_old d r ‹_›
  · rw [extend_size] at hi
    have h := (extend_exact_iff d r).mpr hs (i - d.size) (by omega)
    rwa [Nat.add_sub_of_le (show d.size ≤ i by omega)] at h

theorem fromInputs_decode {p : Build α} (hs : Safe m (p m)) (hw : m + (p m).size ≤ 2^w)
    {i : Nat} (hi : i < (fromInputs m p).size) :
    let a := num (word w i)
    (fromInputs m p).gate i = if a < m then .inp a else (p m).gate (a - m) := by
  rw [num_word (Nat.lt_of_lt_of_le hi hw)]
  exact extend_decode (d := inputsDag m) hs hi

theorem seqB_decode (b : Nat) (p : Build α) (f : α → Build β)
    {j : Nat} (hj : j < (seqB p f b).size) :
    let c := p b
    let r := f c.out (b + c.size)
    (j < c.size ∧ (seqB p f b).gate j = c.gate j) ∨
    (c.size ≤ j ∧ j - c.size < r.size ∧ b + j = (b + c.size) + (j - c.size) ∧
      (seqB p f b).gate j = r.gate (j - c.size)) := by
  simp only [seqB] at hj ⊢
  by_cases h : j < (p b).size
  · exact .inl ⟨h, ite_eq_left h⟩
  · exact .inr ⟨Nat.le_of_not_lt h, by omega, by omega, ite_eq_right h⟩

/-- No nonzero width assumption: an actual query already forces `0 < n`. -/
theorem parB_decode (b : Nat) (p : Nat → Build α) {j : Nat} (hj : j < k*n) :
    j/n < k ∧ j%n < n ∧ b + j = (b + (j/n)*n) + j%n ∧
      (parB k n p b).gate j = (p (j/n) (b + (j/n)*n)).gate (j%n) := by
  have hn : 0 < n := by
    cases n with
    | zero => simp at hj
    | succ => exact Nat.succ_pos _
  refine ⟨(Nat.div_lt_iff_lt_mul hn).mpr hj, Nat.mod_lt _ hn, ?_, rfl⟩
  rw [Nat.add_assoc, Nat.mul_comm (j/n) n, Nat.div_add_mod]

/-- All three queries on one absolute address, charged at every transition. -/
def GateRuns (g : Gen) (params : List Bool) (w space i : Nat) (u : Gate) : Prop :=
  ∀ q, Run g.step g.cost space (g.start params q (word w i)) (g.stop u.tag (u.out w q))

theorem GateRuns.bin_iff {i l r : Nat} {op : Op} :
    GateRuns g params w space i (.bin op l r) ↔
    Run g.step g.cost space (g.start params none (word w i)) (g.stop (.bin op) []) ∧
    Run g.step g.cost space (g.start params (some false) (word w i))
      (g.stop (.bin op) (word w l)) ∧
    Run g.step g.cost space (g.start params (some true) (word w i))
      (g.stop (.bin op) (word w r)) := by
  constructor
  · exact fun h => ⟨h none, h (some false), h (some true)⟩
  · rintro ⟨ht, hl, hr⟩ (_ | (_ | _))
    · exact ht
    · exact hl
    · exact hr

def InputRuns (g : Gen) (params : List Bool) (w space m : Nat) : Prop :=
  ∀ i, i < m → ∀ q,
    Run g.step g.cost space (g.start params q (word w i)) (g.stop .inp (word w i))

def PackRuns (g : Gen) (params : List Bool) (w space b : Nat) (r : Pack α) : Prop :=
  ∀ j, j < r.size → GateRuns g params w space (b + j) (r.gate j)

/-- It is the *same* generator on both segments, with the same tape and budget. -/
theorem extend_realizes_iff {d : Dag} {r : Pack α} (hs : Safe d.size r) :
    g.Realizes params (extend d r) w space ↔
    g.Realizes params d w space ∧ PackRuns g params w space d.size r := by
  constructor
  · intro h
    constructor
    · intro i hi
      rw [← extend_gate_old d r hi]
      exact h i (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))
    · intro j hj
      rw [← (extend_exact_iff d r).mpr hs j hj]
      exact h _ (Nat.add_lt_add_left hj d.size)
  · rintro ⟨ho, hn⟩ i hi
    rw [extend_decode hs hi]
    split
    · exact ho i ‹_›
    · rw [extend_size] at hi
      have h := hn (i - d.size) (by omega)
      rw [Nat.add_sub_of_le (show d.size ≤ i by omega)] at h
      exact h

theorem fromInputs_realizes_iff {p : Build α} (hs : Safe m (p m)) :
    g.Realizes params (fromInputs m p) w space ↔
    InputRuns g params w space m ∧ PackRuns g params w space m (p m) :=
  extend_realizes_iff (d := inputsDag m) hs

theorem PackRuns.pure (a : α) : PackRuns g params w space b (pureB a b) :=
  fun i hi => False.elim (Nat.not_lt_zero i hi)

theorem PackRuns.seq_iff {p : Build α} {f : α → Build β} :
    PackRuns g params w space b (seqB p f b) ↔
    PackRuns g params w space b (p b) ∧
    PackRuns g params w space (b + (p b).size) (f (p b).out (b + (p b).size)) := by
  constructor
  · intro h
    constructor
    · intro j hj
      have a := h j (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _))
      simpa only [seqB, ite_eq_left hj] using a
    · intro j hj
      have a := h ((p b).size + j) (Nat.add_lt_add_left hj (p b).size)
      simpa only [seqB, ite_eq_right (show ¬ (p b).size + j < (p b).size by omega),
        Nat.add_sub_cancel_left, ← Nat.add_assoc] using a
  · rintro ⟨hl, hr⟩ j hj
    rcases seqB_decode b p f hj with ⟨hi, he⟩ | ⟨_, hi, ha, he⟩
    · rw [he]
      exact hl j hi
    · rw [ha, he]
      exact hr _ hi

theorem PackRuns.par_iff {p : Nat → Build α}
    (hlen : ∀ i, i < k → (p i (b + i*n)).size = n) :
    PackRuns g params w space b (parB k n p b) ↔
    ∀ i, i < k → PackRuns g params w space (b + i*n) (p i (b + i*n)) := by
  constructor
  · intro h i hi j hj
    rw [hlen i hi] at hj
    have a := h (i*n+j) (lane_bound hi hj)
    have hd : (i*n+j)/n = i ∧ (i*n+j)%n = j := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hj),
        Nat.div_eq_of_lt hj, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj, Nat.zero_add]
      exact ⟨rfl, rfl⟩
    simpa only [parB, hd.1, hd.2, ← Nat.add_assoc] using a
  · intro h j hj
    obtain ⟨hi, hl, ha, he⟩ := parB_decode (k := k) (n := n) b p hj
    rw [ha, he]
    exact h _ hi _ (by rw [hlen _ hi]; exact hl)

#print axioms fromInputs_decode
#print axioms seqB_decode
#print axioms parB_decode
#print axioms GateRuns.bin_iff
#print axioms extend_realizes_iff
#print axioms fromInputs_realizes_iff
#print axioms PackRuns.seq_iff
#print axioms PackRuns.par_iff

end CCV.Sharing
