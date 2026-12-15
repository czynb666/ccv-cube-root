import CCV.Prefix.Merge
import CCV.Prefix.Rank

namespace CCV.Prefix

/-- Scalar requirements on one transfer, at the *original* gap t. -/
def Allowed (M t c : Nat) : Prop :=
  c ≤ 2*M ∧ c * (t + 2*c) ≤ 8*M^2 ∧ c * (t + 2*c)^3 ≤ 135*M^4

theorem allowed_zero (M t : Nat) : Allowed M t 0 := by simp [Allowed]

theorem allowed_of_energy {M t c : Nat}
    (e : c * (t + 2*c) ≤ 8*M^2 ∧ c * (t + 2*c)^3 ≤ 135*M^4) : Allowed M t c := by
  refine ⟨?_, e⟩
  have sq : 2*c^2 ≤ 8*M^2 := by
    rw [Nat.pow_two, Nat.mul_left_comm 2]
    exact Nat.le_trans (Nat.mul_le_mul_left c (Nat.le_add_left _ _)) e.1
  apply Nat.le_of_not_gt
  intro h
  have high : (2*M)^2 < c^2 := by
    rw [Nat.pow_two, Nat.pow_two]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt h))
      (Nat.mul_lt_mul_of_pos_right h (by omega))
  rw [Nat.mul_pow, show 2^2 = 4 by decide] at high
  omega

/-- `cs` lists the internal cuts in left-to-right order. The tail moves first,
so the lower entry on which we act is `d`, not necessarily the original `b`. -/
inductive Sweep (M : Nat) : List Nat → List Nat → List Nat → Prop where
  | single (a : Nat) : Sweep M [a] [] [a]
  | cons {a b c d : Nat} {bs cs ds : List Nat} :
      Sweep M (b :: bs) cs (d :: ds) → Allowed M (a-b) c →
      Sweep M (a :: b :: bs) (c :: cs) ((a+c) :: (d-c) :: ds)

def edge (cs : List Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => cs[i]?.getD 0

variable {M a b c d : Nat} {xs ys zs bs cs ds : List Nat}

theorem Sweep.head_le (s : Sweep M (b :: bs) cs (d :: ds)) : b ≤ d := by
  cases s with
  | single => exact Nat.le_refl _
  | cons => exact Nat.le_add_right _ _

theorem Sweep.lengths (s : Sweep M xs cs zs) :
    cs.length + 1 = xs.length ∧ zs.length = xs.length := by
  induction s with
  | single => exact ⟨rfl, rfl⟩
  | cons _ _ ih => exact ⟨congrArg Nat.succ ih.1, congrArg Nat.succ ih.2⟩

/-- Clipping at zero can only increase each original-position prefix sum. -/
theorem Sweep.prefix_le (s : Sweep M xs cs zs) (i : Nat) :
    (xs.take i).sum + edge cs i ≤ (zs.take i).sum := by
  induction s generalizing i with
  | single a => cases i <;> simp [edge]
  | @cons a b c d bs cs ds _ _ ih =>
    match i with
    | 0 => simp [edge]
    | 1 => simp [edge]
    | i + 2 =>
      have h := ih (i + 1)
      simp [edge] at h ⊢
      omega

/-- `xs` and `ys` contain only the selected entries, without the common context. -/
def Charge (M : Nat) (xs ys : List Nat) : Prop :=
  xs.length ≤ 4 ∧ ∃ cs zs, Sweep M xs cs zs ∧ ∀ i, top ys i ≤ top (zs.map (· + 2)) i

theorem Charge.pair (hc : Allowed M (a-b) c) (perm : ys.Perm [a+c+2, b-c+2]) :
    Charge M [a,b] ys :=
  ⟨by change 2 ≤ 4; decide, [c], [a+c,b-c], .cons (.single b) hc,
    fun i => Nat.le_of_eq (top_perm perm i)⟩

private theorem sum_take_mono (zs : List Nat) {l j : Nat} (h : l ≤ j) :
    (zs.take l).sum ≤ (zs.take j).sum := by
  induction zs generalizing l j with
  | nil => simp
  | cons z zs ih =>
    cases l with
    | zero => simp
    | succ l =>
      cases j with
      | zero => omega
      | succ j => simpa using Nat.add_le_add_left (ih (Nat.le_of_succ_le_succ h)) z

private theorem sum_take_bump (zs : List Nat) {j : Nat} (h : j ≤ zs.length) :
    (zs.take j).sum + 2*j ≤ top (zs.map (· + 2)) j := by
  induction zs generalizing j with
  | nil => simp at h; simp [h]
  | cons z zs ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [List.map_cons, top_cons]
      apply Nat.le_trans _ (Nat.le_max_right _ _)
      have := ih (Nat.le_of_succ_le_succ h)
      simp only [List.take_succ_cons, List.sum_cons]
      omega

/-- Use the `l` positive outputs for the product estimate; the first `j` original
positions of the virtual table supply all `2*j` units, even when `l < j`. -/
theorem Charge.of_prefix (s : Sweep M xs cs zs) (short : xs.length ≤ 4)
    (size : ys.length ≤ xs.length)
    (bound : ∀ j, 1 ≤ j → j ≤ ys.length →
      ∃ l, l ≤ j ∧ top ys j ≤ (xs.take l).sum + edge cs l + 2*j) :
    Charge M xs ys := by
  refine ⟨short, cs, zs, s, ?_⟩
  have small (j : Nat) (hj : j ≤ ys.length) : top ys j ≤ top (zs.map (· + 2)) j := by
    by_cases hz : j = 0
    · simp [hz]
    obtain ⟨l, hl, hb⟩ := bound j (by omega) hj
    have len := s.lengths.2
    exact Nat.le_trans hb (Nat.le_trans
      (Nat.add_le_add_right (Nat.le_trans (s.prefix_le l) (sum_take_mono zs hl)) _)
      (sum_take_bump zs (by omega)))
  intro i
  rcases Nat.le_total i ys.length with h | h
  · exact small i h
  · rw [top_eq_sum ys h, ← top_eq_sum ys (Nat.le_refl _)]
    exact Nat.le_trans (small _ (Nat.le_refl _)) (top_mono _ h)

#print axioms allowed_of_energy
#print axioms Sweep.head_le
#print axioms Sweep.lengths
#print axioms Sweep.prefix_le
#print axioms Charge.pair
#print axioms Charge.of_prefix

end CCV.Prefix
