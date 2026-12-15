import CCV.ProbeCursor.Head
import CCV.ProbeCursor.FieldsWord

namespace CCV.ProbeCursor.WordPath
open IndexExpr Registers BuildCursor Short

set_option autoImplicit false

private def branch (w : Nat) := decide (w%2 = 0)
private def atBit (w k : Nat) := w / (2^k * 2^k)
private def test (w : Nat) := w/2%2 = 0
private def value (w n : Nat) := total (fun k => 2^k * (branch (atBit w k)).toNat) n

private theorem step (w n : Nat) : atBit w (n+1) = atBit w n / 4 := by
  rw [atBit, atBit, Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_mul_mul_comm]

private theorem bit_path {R : Nat → Prop} {w a : Nat} {f : Bool → Words.Expr}
    (ha : test w → R a) (hf : ¬ test w → Along R (w/4) (f (branch w))) :
    Along R w (bitTree a f) := by
  unfold test at ha hf
  simp only [bitTree, Along, Nat.div_div_eq_div_mul]
  by_cases h : w%2 = 0 <;> by_cases k : w/2%2 = 0 <;>
    simp only [branch, h, k, decide_true, decide_false, ite_true, ite_false] at hf ⊢
  all_goals first | exact ha k | exact hf (by decide)

private theorem word_path {R : Nat → Prop} (w n : Nat) (a : Nat → Nat) (f : Nat → Words.Expr)
    (ha : ∀ k, k < n → (∀ j, j < k → ¬test (atBit w j)) → test (atBit w k) → R (a k))
    (hf : (∀ k, k < n → ¬test (atBit w k)) → Along R (atBit w n) (f (value w n))) :
    Along R w (wordTree a n f) := by
  induction n generalizing f with
  | zero =>
    rw [wordTree]
    simpa [atBit, value, total] using hf (by intros; omega)
  | succ n ih =>
    rw [wordTree]
    apply ih _ (fun k h => ha k (Nat.lt_succ_of_lt h))
    intro prev
    apply bit_path (ha n (Nat.lt_succ_self _) prev)
    intro last
    have done := hf (fun k h => by
      by_cases e : k = n
      · rwa [e]
      · exact prev k (by omega))
    rw [step] at done
    exact done

variable {z i raw : Nat}

private theorem branch_eq (w : Nat) : 1 - w%2 = (branch w).toNat := by
  unfold branch
  by_cases h : w%2 = 0
  · rw [h]; rfl
  · rw [show w%2 = 1 by omega]; rfl

def bit (w a : E) (f : E → E → E) :=
  Expr.iteLt (w/2%2) 1 a (f (1-w%2) (w/4))

theorem bit_ok {w a : E} {f : E → E → E} {F : Bool → Words.Expr}
    (hf : ∀ c p (C : Bool), val z i c = C.toNat → Targets z i raw p (f c p) (F C)) :
    Targets z i raw w (bit w a f) (bitTree (val z i a) F) := by
  apply bit_path
  · intro stop
    right
    change val z i a = if val z i w/2%2 < 1 then val z i a else _
    exact (ite_eq_left (show val z i w/2%2 < 1 from Nat.lt_one_iff.mpr stop)).symm
  · intro go
    have e : val z i (bit w a f) = val z i (f (1-w%2) (w/4)) :=
      ite_eq_right (show ¬ val z i w/2%2 < 1 from fun h => go (Nat.lt_one_iff.mp h))
    rw [e]
    exact hf _ _ _ (branch_eq _)

private def place (s : E) : Expr 2 := TreeCursor.Twig.place s.wk (.var 0)
private def row (s w : E) : Expr 2 := w.wk / (place s * place s)
private def stop (s w : E) : Expr 2 := .iteLt (row s w/2%2) 1 1 0
private def bits (n s w : E) : E := .sum n (place s * (1-row s w%2))

variable {n s w : E}

private theorem eval_place (hs : val z i s = 2^val z i n) {k : Nat} (hk : k < val z i n) :
    wireVal z i (place s) k = 2^k := by
  rw [wireVal, place, TreeCursor.Twig.eval_place, TransCursor.eval_shift]
  change min (val z i s+1) (2^k) = _
  rw [hs, Nat.min_eq_right (Nat.le_succ_of_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hk)))]

private theorem eval_row (hs : val z i s = 2^val z i n) {k : Nat} (hk : k < val z i n) :
    wireVal z i (row s w) k = atBit (val z i w) k := by
  change wireVal z i w.wk k / (wireVal z i (place s) k * wireVal z i (place s) k) = _
  rw [BuildCursor.wk, eval_place hs hk]; rfl

private theorem eval_stop (hs : val z i s = 2^val z i n) {k : Nat} (hk : k < val z i n) :
    0 < wireVal z i (stop s w) k ↔ test (atBit (val z i w) k) := by
  change 0 < (if wireVal z i (row s w) k/2%2 < 1 then 1 else 0) ↔ _
  rw [eval_row hs hk]
  unfold test
  split <;> omega

private theorem eval_bits (hs : val z i s = 2^val z i n) :
    val z i (bits n s w) = value (val z i w) (val z i n) := by
  rw [val, bits, Expr.eval, value]
  apply sum_congr
  intro k hk
  change wireVal z i (place s) k * (1-wireVal z i (row s w) k%2) = _
  rw [eval_place hs hk, eval_row hs hk, branch_eq]

/-- The first pair of path bits selecting a test ends the search. If
    all pairs go to the continuation they encode a low-bit-first word. -/
def word (n s w : E) (a : E → E) (f : E → E → E) : E :=
  let k := Post.findBounded n (stop s w)
  .iteLt k n (a k) (f (bits n s w) (w/(s*s)))

theorem word_ok {a : E → E} {A : Nat → Nat} {f : E → E → E} {F : Nat → Words.Expr}
    (hs : val z i s = 2^val z i n) (ha : ∀ j, val z i (a j) = A (val z i j))
    (hf : ∀ u p, Targets z i raw p (f u p) (F (val z i u))) :
    Targets z i raw w (word n s w a f) (wordTree A (val z i n) F) := by
  let q := Post.findBounded n (stop s w)
  have e : val z i (word n s w a f) = if val z i q < val z i n then val z i (a q)
      else val z i (f (bits n s w) (w/(s*s))) := rfl
  apply word_path
  · intro k hk prev testk
    right
    obtain ⟨hl, ht, hn⟩ := Post.findBounded_spec n (stop s w) z (arg i)
      ⟨k,hk,(eval_stop hs hk).mpr testk⟩
    change val z i q < val z i n at hl
    have eq : val z i q = k := by
      by_cases h : val z i q < k
      · exact False.elim (prev _ h ((eval_stop hs hl).mp ht))
      by_cases h' : k < val z i q
      · exact False.elim (Nat.ne_of_gt ((eval_stop hs hk).mpr testk) (hn k h'))
      omega
    rw [e, ite_eq_left hl, ha, eq]
  · intro next
    have he : val z i q = val z i n := Post.findBounded_of_none n (stop s w) z (arg i)
      (fun k hk => Nat.eq_zero_of_not_pos fun h => next _ hk ((eval_stop hs hk).mp h))
    rw [e, he, ite_eq_right (Nat.lt_irrefl _)]
    have h := hf (bits n s w) (w/(s*s))
    have ht : val z i (w/(s*s)) = atBit (val z i w) (val z i n) :=
      congrArg (fun a => val z i w / (a*a)) hs
    unfold Targets at h
    rw [ht, eval_bits hs] at h
    exact h

#print axioms bit_ok
#print axioms word_ok
end CCV.ProbeCursor.WordPath
