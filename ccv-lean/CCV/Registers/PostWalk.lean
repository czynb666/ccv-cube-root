import CCV.Registers.PostStep
import CCV.Registers.PostCode

namespace CCV.Registers.Post

open CCV.Replay CCV.Sharing CCV.Series

variable {n h j l w i : Nat}

/-- At height `h+1` each child owns `volume n h - n` internal gates.
    Thus `j+2*n < 2*volume n h` says precisely that we must descend. -/
theorem visit_yields (op : Op) (b : Nat) (hn : 0 < n) (hj : j < wordTreeN h n)
    (hl : l*n + volume n h < 2^w) :
    Yields n w (visit op) (bank (b+j) (volume n h) (j+n+n) (l*n) 0) (walk op n h l b j) := by
  induction h generalizing b l j with
  | zero => simp [wordTreeN] at hj
  | succ t ih =>
    rw [volume_succ] at hl ⊢
    rw [wordTreeN_succ] at hj
    have he := volume_eq n t
    have hv : volume n t + volume n t < 2^w := by omega
    have ht : volume n t + n < 2^w := by omega
    by_cases left : j < wordTreeN t n
    · rw [walk_left op l b left]
      exact Yields.more (show j+n+n < volume n t + volume n t by omega)
        (shrink_left _ _ hv ht (by omega)) (ih b left (by omega))
    have ge := Nat.le_of_not_lt left
    by_cases right : j - wordTreeN t n < wordTreeN t n
    · rw [walk_right op l b ge right]
      have pos : b + wordTreeN t n + (j - wordTreeN t n) = b+j := by omega
      have base : (l + 2^t)*n = l*n + volume n t := Nat.add_mul _ _ _
      have sub : (j+n+n) - volume n t + n = (j-wordTreeN t n)+n+n := by omega
      have tail := ih (b+wordTreeN t n) (l := l+2^t) right (by rw [base]; omega)
      rw [pos, base, ← sub] at tail
      exact Yields.more (show j+n+n < volume n t + volume n t by omega)
        (shrink_right _ hv ht (by omega) (by omega) (by omega)) tail
    have last : wordTreeN t n + wordTreeN t n ≤ j := by omega
    refine .pre (.stop (show volume n t + volume n t ≤ j+n+n by omega)) ?_
    cases t with
    | zero =>
      have z : volume n 0 = n := Nat.one_mul _
      rw [z, walk_leaf]
      have out := finish_outer (w := w) (n := n) (l := l*n) (u := j+n+n) op (b+j)
        (by omega) (by omega)
      rwa [show j+n+n-(n+n) = j by omega] at out
    | succ t =>
      rw [walk_node op l b (Nat.succ_pos _) last]
      have ht := volume_eq n t
      have lt : n < volume n (t+1) := by rw [volume_succ]; omega
      exact finish_inner op _ _ _ hv lt

def prepare : Stmt 6 := .seq (.cover span .param) (Recipes.mul span tmp .param (.reg span))

def init (a v : Nat) : Bank 6 := put (start addr a) span v

theorem prepare_runs (i : Nat) (hp : 2^rounds n < 2^w) (hv : volume n (rounds n) < 2^w) :
    Runs n w prepare (start addr i) (init i (volume n (rounds n))) := by
  refine .seq (Runs.cover (x := .param) (by intro h; cases h) hp) ?_
  let s := init i (2^rounds n)
  have eq : n * s span = volume n (rounds n) := Nat.mul_comm n _
  have hx : n * s span < 2^w := by rwa [eq]
  have mul := Recipes.mul_runs (s := s) (n := n) (w := w) span tmp .param (.reg span)
    (by decide) (by intro h; cases h) (by intro h; cases h) hp hx
  exact mul.trans_eq (bank_ext rfl eq rfl rfl rfl rfl)

private def bias : Stmt 6 :=
  .seq (.sub index (.reg addr) (.reg span) false) <|
  .seq (.add index (.reg index) .param false) <|
  .seq (.add index (.reg index) .param false) (.seq (.inc two) (.inc two))

private theorem bias_runs (i v : Nat) (hi : i-v+n+n < 2^w) (hw : 2 < 2^w) :
    Runs n w bias (init i v) (bank i v (i-v+n+n) 0 0) := by
  refine .seq .sub (.seq (.add (show i-v+n < 2^w by omega)) (.seq (.add hi)
    (.seq (.add (show 1 < 2^w by omega)) ?_)))
  exact (Runs.inc (j := two) hw).trans_eq (bank_ext rfl rfl rfl rfl rfl rfl)

def program (op : Op) : Query 6 := .pre prepare
  (.branch (.reg addr) (.reg span) (.inp addr) (.pre bias (visit op)))

theorem bounds (n : Nat) : 2 * volume n (rounds n) + 2 < 2^(3 * sizeBits n) ∧
    2^rounds n < 2^(3 * sizeBits n) := by
  refine ⟨Nat.lt_of_lt_of_le (count_fit n) (polynomial_fit n 3), ?_⟩
  apply Nat.pow_lt_pow_right (by decide)
  have := rounds_le n
  have : 0 < sizeBits n := Nat.succ_pos _
  omega

theorem query (op : Op) (n i : Nat) (hi : i < (family op n).size) :
    Yields n (3 * sizeBits n) (program op) (start addr i) ((family op n).gate i) := by
  obtain ⟨cap, hp⟩ := bounds n
  rw [family] at hi ⊢
  rw [lookup hi]
  rw [size] at hi
  have hv := volume_eq n (rounds n)
  refine .pre (prepare_runs i hp (by omega)) ?_
  split
  · rename_i lt
    exact .yes lt .inp
  · rename_i ge
    have hn : 0 < n := by
      cases n with
      | zero => simp [volume, wordTreeN] at hi
      | succ => omega
    have tail := visit_yields (w := 3*sizeBits n) (h := rounds n) (l := 0)
      (j := i - volume n (rounds n)) op (volume n (rounds n)) hn (by omega) (by rw [Nat.zero_mul]; omega)
    rw [Nat.zero_mul, Nat.add_sub_of_le (Nat.le_of_not_lt ge)] at tail
    exact .no (Nat.le_of_not_lt ge) (.pre (bias_runs _ _ (by omega) (by omega)) tail)

#print axioms visit_yields
#print axioms prepare_runs
#print axioms query

end CCV.Registers.Post
