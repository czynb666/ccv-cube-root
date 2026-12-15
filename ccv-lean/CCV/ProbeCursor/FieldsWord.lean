import CCV.MixedProbe.Panel
import CCV.TransCursor.Base

namespace CCV.ProbeCursor.Short
open IndexExpr Registers RowCursor
open MixedInput (numBits lane)
open MixedProbe (addr)

def bitTree (a : Nat) (f : Bool → Words.Expr) : Words.Expr :=
  .or (.and (.var a) (f true)) (.and (.not (.var a)) (f false))

def wordTree (a : Nat → Nat) : Nat → (Nat → Words.Expr) → Words.Expr
  | 0, f => f 0
  | w+1, f => wordTree a w fun lo => bitTree (a w) fun c => f (lo + 2^w * c.toNat)

private abbrev Reader := (Nat → Nat) → Nat → (Nat → Words.Expr) → Words.Expr

private def op (read : Reader) (m P N r u : Nat) (f : Option Nat → Words.Expr) : Words.Expr :=
  let a := addr m P N (lane P (2*r+u))
  bitTree (a 1) fun present =>
    if present then read (fun j => a (j+4)) (numBits P) (fun k => f (some k))
    else f none

def opTree := op wordTree

-- Expose all three occurrences of the private recursion in MixedProbe.Panel.
theorem panel_eq (m P N r : Nat) (f : MixedProbe.Fields) :
    MixedProbe.fields m P N r f =
      bitTree (addr m P N (lane P (2*r)) 2) fun c =>
      wordTree (addr m P N (4*P+3+(3*P+1+r))) (numBits P) fun k =>
      opTree m P N r 0 fun p => opTree m P N r 1 (f c k p) := by
  let panel := fun read : Reader =>
    bitTree (addr m P N (lane P (2*r)) 2) fun c =>
    read (addr m P N (4*P+3+(3*P+1+r))) (numBits P) fun k =>
    op read m P N r 0 fun p => op read m P N r 1 (f c k p)
  refine congrArg panel (a₂ := wordTree) ?_
  funext a w
  induction w with
  | zero => rfl
  | succ w ih =>
    funext g
    rw [wordTree, ← ih]
    rfl

-- The prefix at level i has exactly i low bits. Read the last bit into
-- the continuation to match wordTree's recursion on the width.
private theorem walk (a : Nat → Nat) (w : Nat) (T : Nat → Nat → Words.Expr)
    (step : ∀ i, i < w → ∀ k, k < 2^i → T i k =
      bitTree (a i) (fun c => T (i+1) (k + 2^i * c.toNat)))
    (f : Nat → Words.Expr) (leaf : ∀ k, k < 2^w → T w k = f k) :
    T 0 0 = wordTree a w f := by
  induction w generalizing f with
  | zero => exact leaf 0 (by decide)
  | succ w ih =>
    rw [wordTree]
    apply ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    intro k hk
    rw [step w (Nat.lt_succ_self _) k hk]
    refine congrArg (bitTree _) (funext fun c => leaf _ ?_)
    rw [Nat.pow_succ]
    cases c <;> simp [Bool.toNat] <;> omega

private def pair {α : Type} (s p : α) : Fin 2 → α := Fin.cases s (fun _ => p)

private theorem eval_pair {v : Nat} (s p : Expr v) (z : Nat) (d : Bank v) :
    (fun j => (pair s p j).eval z d) = pair (s.eval z d) (p.eval z d) := by
  funext j
  cases j using Fin.cases <;> rfl

private theorem cap_pair (s p : Expr 2) (z cap : Nat) (d : Bank 2) :
    (fun j => min cap ((pair s p j).eval z d)) =
      pair (min cap (s.eval z d)) (min cap (p.eval z d)) := by
  funext j
  cases j using Fin.cases <;> rfl

/-- At level i, p = 2^i + k stores both the level and the low bits k.
    The leading one reaches s = 2^w precisely at a leaf. -/
private def rule : Rule 2 :=
  let s : Expr 2 := .var 0
  let p : Expr 2 := .var 1
  let test : Rule 2 := .out p.log
  let high : Rule 2 := .again (pair s (p + p.top + p.top))
  let low : Rule 2 := .again (pair s (p + p.top))
  .iteLt p s (.or (.and test high) (.and (.not test) low)) (.out p)

private theorem rule_step (z s i k a : Nat) (out : Nat → Words.Expr) (go : Bank 2 → Words.Expr)
    (hi : 2^(i+1) ≤ s) (hk : k < 2^i) (ht : out i = .var a) :
    rule.eval z (s*2) out go (pair s (2^i+k)) =
      bitTree a (fun c => go (pair s (2^(i+1) + (k + 2^i * c.toNat)))) := by
  have ne : 2^i+k ≠ 0 := by omega
  have log : (2^i+k).log2 = i := by
    have := (Nat.le_log2 ne).mpr (Nat.le_add_right (2^i) k)
    have := (Nat.log2_lt ne).mpr (show 2^i+k < 2^(i+1) by rw [Nat.pow_succ]; omega)
    omega
  rw [Nat.pow_succ] at hi ⊢
  have hi' : min (s*2) (2^i+k + 2^(2^i+k).log2 + 2^(2^i+k).log2) =
      2^i*2 + (k + 2^i * true.toNat) := by rw [log]; simp [Bool.toNat]; omega
  have lo' : min (s*2) (2^i+k + 2^(2^i+k).log2) =
      2^i*2 + (k + 2^i * false.toNat) := by rw [log]; simp [Bool.toNat]; omega
  simp only [rule, Rule.eval, cap_pair]
  erw [ite_eq_left (show 2^i+k < s by omega), Nat.min_eq_right (show s ≤ s*2 by omega),
    hi', lo', show out (2^i+k).log2 = .var a by rw [log, ht]]
  rfl

private theorem run_rule (z s w : Nat) (out : Nat → Words.Expr) (a : Nat → Nat)
    (f : Nat → Words.Expr) (hs : s = 2^w) (ht : ∀ i, i < w → out i = .var (a i))
    (hf : ∀ k, out (s+k) = f k) :
    rule.run z (s*2) out (w+1) (pair s 1) = wordTree a w f := by
  let T := fun i k => rule.run z (s*2) out (w-i+1) (pair s (2^i+k))
  refine walk a w T ?_ f ?_
  · intro i hi k hk
    unfold T
    rw [Rule.run, show w-i = w-(i+1)+1 by omega]
    exact rule_step z s i k (a i) out _ (hs ▸ Nat.pow_le_pow_right (by decide) hi) hk (ht i hi)
  · intro k _
    unfold T
    rw [Rule.run, ← hs, rule, Rule.eval]
    erw [ite_eq_right (show ¬ s+k < s by omega)]
    exact hf k

variable {v : Nat}
open TransCursor (get up eval_get eval_up eval_shift)

-- Requests below s name a bit position. The others carry the marked leaf.
private def dispatch (s : Expr v) (a : Expr (v+1)) (body : Term (v+1)) : Term (v+1) :=
  .iteLt (.var 0) s.wk (.var a) (get (up body) (.var 0 - s.wk))

def word (w s : Expr v) (a : Expr (v+1)) (body : Term (v+1)) : Term v :=
  .iter (w+1) (s*2) (pair s 1) rule (dispatch s a body)

theorem eval_word (w s : Expr v) (a : Expr (v+1)) (body : Term (v+1)) (z : Nat) (d : Bank v)
    (hs : s.eval z d = 2^w.eval z d) :
    (word w s a body).eval z d = wordTree (fun i => a.eval z (push i d)) (w.eval z d)
      (fun k => body.eval z (push k d)) := by
  rw [word, Term.eval, eval_pair]
  refine run_rule z (s.eval z d) (w.eval z d) (fun j => (dispatch s a body).eval z (push j d))
    _ _ hs ?_ ?_
  · intro i hi
    have h : i < s.eval z d := by rw [hs]; exact Nat.lt_trans hi Nat.lt_two_pow_self
    rw [dispatch, Term.eval, eval_shift]
    erw [ite_eq_left h]
    rfl
  · intro k
    rw [dispatch, Term.eval, eval_shift]
    erw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right (s.eval z d) k))]
    rw [eval_get, eval_up]
    change body.eval z (push (s.eval z d+k - s.wk.eval z (push (s.eval z d+k) d)) d) = _
    rw [eval_shift, Nat.add_sub_cancel_left]

#print axioms panel_eq
#print axioms eval_word

end CCV.ProbeCursor.Short
