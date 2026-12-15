import CCV.ProbeCursor.Trail
import CCV.TreeCursor.FoldEq

namespace CCV.ProbeCursor.Split
open IndexExpr Registers TreeCursor

set_option autoImplicit false

/- At level i, rounding up is controlled by the i-th path bit. The
   accumulated rounding correction is exactly the low i bits of w. -/
def part (n w i : Nat) := (n + w % 2^i) / 2^i
def skip (d n w : Nat) := total (fun i => if w / 2^i % 2 = 0 then 0 else part n w i / 2) d
def scale (d n w : Nat) := 1 + total (fun i => if 1 < part n w i then 2^i else 0) d

private theorem step (n w i : Nat) : part n w (i+1) = part ((n+w%2)/2) (w/2) i := by
  rw [part, part, Nat.pow_succ', Nat.mod_mul, ← Nat.add_assoc, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

private theorem skip_step (d n w : Nat) :
    skip (d+1) n w = (if w%2 = 0 then 0 else n/2) + skip d ((n+w%2)/2) (w/2) := by
  have he : part n w 0 = n := by simp [part, Nat.mod_one]
  rw [skip, sum_head, he, Nat.pow_zero, Nat.div_one]
  refine congrArg (_ + ·) (sum_congr fun i _ => ?_)
  rw [step, Nat.pow_succ', ← Nat.div_div_eq_div_mul]

private theorem scale_step (d n w : Nat) (hn : 1 < n) :
    scale (d+1) n w = 2 * scale d ((n+w%2)/2) (w/2) := by
  have he : part n w 0 = n := by simp [part, Nat.mod_one]
  rw [scale, sum_head, he, ite_eq_left hn, Nat.pow_zero, ← Nat.add_assoc, scale,
    Nat.mul_add, Nat.mul_one, ← sum_double]
  refine congrArg (2 + ·) (sum_congr fun i _ => ?_)
  rw [step, Nat.pow_succ']; split <;> simp

private theorem one (d w : Nat) : skip d 1 w = 0 ∧ scale d 1 w = 1 := by
  have hl (i : Nat) : part 1 w i < 2 := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    have := Nat.mod_lt w (Nat.two_pow_pos i)
    omega
  have he (i : Nat) : part 1 w i / 2 = 0 := Nat.div_eq_of_lt (hl _)
  have hr (i : Nat) : ¬ 1 < part 1 w i := by have := hl i; omega
  simp [skip, scale, he, hr, sum_empty]

variable {R : Nat → Prop} {n d w : Nat} {f : Nat → Words.Expr}

theorem along (c : Bool) (hd : n ≤ 2^d)
    (body : skip d n w < n → Along R (w / scale d n w) (f (skip d n w))) :
    Along R w (Fold.tree c n f) := by
  induction d generalizing n w f with
  | zero =>
    match n with
    | 0 => rw [Fold.tree_zero]; trivial
    | 1 => rw [Fold.tree_one]; simpa [skip, scale, total] using body (Nat.zero_lt_one)
    | n+2 => rw [Nat.pow_zero] at hd; omega
  | succ d ih =>
    rcases show n = 0 ∨ n = 1 ∨ 1 < n by omega with rfl | rfl | hn
    · rw [Fold.tree_zero]; trivial
    · rw [Fold.tree_one]
      rw [(one _ _).1, (one _ _).2, Nat.div_one] at body
      exact body Nat.zero_lt_one
    rw [Nat.pow_succ] at hd
    rw [skip_step, scale_step d n w hn, ← Nat.div_div_eq_div_mul] at body
    rw [Fold.tree_split _ _ hn]
    by_cases hl : w%2 = 0
    · rw [ite_eq_left hl, Nat.zero_add, hl, Nat.add_zero] at body
      have sub := ih (n := n/2) (w := w/2) (f := f) (by omega) (fun h => body (by omega))
      cases c <;> simpa only [Bool.false_eq_true, ite_false, ite_true, Along, ite_eq_left hl] using sub
    · rw [ite_eq_right hl, show (n+w%2)/2 = n-n/2 by omega] at body
      have sub := ih (n := n-n/2) (w := w/2) (f := fun i => f (n/2+i)) (by omega)
        (fun h => body (by omega))
      cases c <;> simpa only [Bool.false_eq_true, ite_false, ite_true, Along, ite_eq_right hl] using sub

def index (n w : Nat) := skip (n.log2+1) n w
def rest (n w : Nat) := w / scale (n.log2+1) n w

theorem any (body : index n w < n → Along R (rest n w) (f (index n w))) :
    Along R w (Encoding.anyTree n f) :=
  along false (Nat.le_of_lt Nat.lt_log2_self) body

variable {v : Nat}

private def unitE (n : Expr v) : Expr (v+1) := Twig.place n.wk (.var 0)
private def partE (n w : Expr v) : Expr (v+1) := (n.wk + w.wk % unitE n) / unitE n

def indexE (n w : Expr v) : Expr v :=
  .sum (n.log+1) (.iteLt (w.wk / unitE n % 2) 1 0 (partE n w / 2))

def restE (n w : Expr v) : Expr v :=
  w / (1 + .sum (n.log+1) (.iteLt 1 (partE n w) (unitE n) 0))

private theorem eval_unitE (n : Expr v) (z : Nat) (s : Bank v) (i : Nat)
    (hi : i < (n.eval z s).log2+1) : (unitE n).eval z (push i s) = 2^i := by
  rw [unitE, Twig.eval_place, Expr.eval_wk]
  change min (n.eval z s+1) (2^i) = _
  apply Nat.min_eq_right
  by_cases h : n.eval z s = 0
  · rw [h] at hi ⊢
    have hz : (0 : Nat).log2 = 0 := rfl
    rw [hz] at hi
    rw [show i = 0 by omega]; decide
  · exact Nat.le_succ_of_le ((Nat.le_log2 h).mp (by omega))

private theorem eval_partE (n w : Expr v) (z : Nat) (s : Bank v) (i : Nat)
    (hi : i < (n.eval z s).log2+1) :
    (partE n w).eval z (push i s) = part (n.eval z s) (w.eval z s) i := by
  change (n.wk.eval z (push i s) + w.wk.eval z (push i s) % (unitE n).eval z (push i s)) /
    (unitE n).eval z (push i s) = _
  rw [Expr.eval_wk, Expr.eval_wk, eval_unitE n z s i hi]; rfl

theorem eval_indexE (n w : Expr v) (z : Nat) (s : Bank v) :
    (indexE n w).eval z s = index (n.eval z s) (w.eval z s) := by
  rw [indexE, Expr.eval, index, skip]
  apply sum_congr
  intro i hi
  change (if w.wk.eval z (push i s) / (unitE n).eval z (push i s) % 2 < 1 then 0
    else (partE n w).eval z (push i s) / 2) = _
  rw [Expr.eval_wk, eval_unitE n z s i hi, eval_partE n w z s i hi]
  simp only [Nat.lt_one_iff]; rfl

theorem eval_restE (n w : Expr v) (z : Nat) (s : Bank v) :
    (restE n w).eval z s = rest (n.eval z s) (w.eval z s) := by
  let e := Expr.sum (n.log+1) (.iteLt 1 (partE n w) (unitE n) 0)
  change w.eval z s / (1+e.eval z s) = _
  unfold rest scale
  refine congrArg (fun t => w.eval z s / (1+t)) ?_
  unfold e
  rw [Expr.eval]
  apply sum_congr
  intro i hi
  change (if 1 < (partE n w).eval z (push i s) then (unitE n).eval z (push i s) else 0) = _
  rw [eval_unitE n z s i hi, eval_partE n w z s i hi]

#print axioms any
#print axioms eval_indexE
#print axioms eval_restE
end CCV.ProbeCursor.Split
