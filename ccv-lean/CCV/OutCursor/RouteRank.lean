import CCV.TreeCursor.TwigBit
import CCV.IndexExpr.Formula

namespace CCV.OutCursor.RouteRank
open IndexExpr Registers Sharing TreeCursor

private theorem total_head (f : Nat → Nat) (m : Nat) :
    total f (m+1) = f 0 + total (fun k => f (k+1)) m := by
  induction m with
  | zero => simp [total]
  | succ m ih => rw [total, ih, total, Nat.add_assoc]

private theorem total_pair (f : Nat → Nat) (m : Nat) :
    total f m = total (fun k => f (2*k+1)) (m/2) + total (fun k => f (2*k)) (m-m/2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [total, ih]
    by_cases he : m = 2*(m/2)
    · rw [show (m+1)/2 = m/2 by omega, show m+1-m/2 = m-m/2+1 by omega,
        total, show 2*(m-m/2) = m by omega, Nat.add_assoc]
    · rw [show (m+1)-(m+1)/2 = m-m/2 by omega, show (m+1)/2 = m/2+1 by omega,
        total, show 2*(m/2)+1 = m by omega]
      omega

/-- Number the virtual leaves by low bits first, odd going left and even right.
    A zero bit crosses an entire padded left subtree. The final block has
    height one, for the two pins and their AND. -/
private def anchor (d k : Nat) : Nat :=
  total (fun t => if (Encoding.Extra.digit k t).toNat < 1 then slots (d-t) else 0) d

private theorem anchor_step (d k : Nat) :
    anchor (d+1) k = (if k%2 = 1 then 0 else slots (d+1)) + anchor d (k/2) := by
  unfold anchor
  rw [total_head]
  by_cases h : k%2 = 1 <;> simp [Encoding.Extra.digit, h]

private theorem anchor_lt (d k : Nat) : anchor d k < slots (d+1) := by
  induction d generalizing k with
  | zero => exact slots_pos _
  | succ d ih =>
    rw [anchor_step, slots_step (d+1)]
    have := ih (k/2)
    split <;> omega

/-- Count occupied virtual blocks starting strictly before a query. Only
    a query for the left input of an AND needs this logical row number. -/
def rank (m d j : Nat) := total (fun k => if anchor d k < j then 1 else 0) m

theorem singleton (d : Nat) : rank 1 d (slots d - 1) = 0 := by
  have h : ¬anchor d 0 < slots d - 1 := by
    cases d with
    | zero => exact Nat.not_lt_zero _
    | succ d => rw [anchor_step, ite_eq_right (by decide)]; omega
  simp only [rank, total, ite_eq_right h]

private theorem even (d j k : Nat) :
    anchor (d+1) (2*k) < j ↔ anchor d k < j - slots (d+1) := by
  rw [anchor_step, ite_eq_right (by omega), show 2*k/2 = k by omega]
  omega

private theorem odd (d k : Nat) : anchor (d+1) (2*k+1) = anchor d k := by
  rw [anchor_step, ite_eq_left (by omega), show (2*k+1)/2 = k by omega, Nat.zero_add]

theorem left (m d j : Nat) (hj : j < slots (d+1)) : rank m (d+1) j = rank (m/2) d j := by
  have zero (n : Nat) : total (fun _ => 0) n = 0 := by induction n <;> simp_all [total]
  unfold rank
  rw [total_pair]
  simp only [odd, even, Nat.sub_eq_zero_of_le (Nat.le_of_lt hj), Nat.not_lt_zero,
    ite_false, zero, Nat.add_zero]

theorem right (m d j : Nat) (hj : slots (d+1) ≤ j) :
    rank m (d+1) j = m/2 + rank (m-m/2) d (j-slots (d+1)) := by
  have one (n : Nat) : total (fun _ => 1) n = n := by induction n <;> simp_all [total]
  have h (k : Nat) : anchor d k < j := Nat.lt_of_lt_of_le (anchor_lt d k) hj
  unfold rank
  rw [total_pair]
  simp only [odd, even, ite_eq_left (h _), one]

variable {v : Nat}

private def anchorExpr (d span k : Expr v) : Expr v :=
  let t : Expr (v+1) := .var 0
  .sum d (.iteLt (Twig.digit k.wk t) 1 (Twig.place span.wk (d.wk-t) * 2 - 1) 0)

private theorem eval_anchor (d span k : Expr v) (z : Nat) (x : Bank v)
    (hs : span.eval z x = 2^d.eval z x) :
    (anchorExpr d span k).eval z x = anchor (d.eval z x) (k.eval z x) := by
  unfold anchorExpr anchor
  rw [Expr.eval]
  refine congrArg (fun f => total f (d.eval z x)) (funext fun t => ?_)
  let u : Expr (v+1) := .var 0
  have bit : (Twig.digit k.wk u).eval z (push t x) =
      (Encoding.Extra.digit (k.eval z x) t).toNat := by
    rw [Twig.eval_digit, Expr.eval_wk]; rfl
  have size : (Twig.place span.wk (d.wk-u)).eval z (push t x) = 2^(d.eval z x - t) := by
    rw [Twig.eval_place]
    change min (span.wk.eval z (push t x) + 1) (2^(d.wk.eval z (push t x) - t)) = _
    rw [Expr.eval_wk, Expr.eval_wk]
    exact Nat.min_eq_right (Nat.le_succ_of_le (hs ▸
      Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le (d.eval z x) t)))
  change (if (Twig.digit k.wk u).eval z (push t x) < 1 then
    (Twig.place span.wk (d.wk-u)).eval z (push t x) * 2 - 1 else 0) = _
  rw [bit, size, slots, Nat.pow_succ]

def row (n j : Expr v) : Expr v :=
  let h := Level.ceil (.ofExpr n)
  .sum n (.iteLt (anchorExpr h.h.term.wk h.pow.wk (.var 0)) j.wk 1 0)

theorem eval_row (n j : Expr v) (z : Nat) (x : Bank v) :
    (row n j).eval z x = rank (n.eval z x) (Series.rounds (n.eval z x)) (j.eval z x) := by
  let h := Level.ceil (Form.ofExpr n)
  unfold row rank
  rw [Expr.eval]
  refine congrArg (fun f => total f (n.eval z x)) (funext fun k => ?_)
  have hd : h.h.term.wk.eval z (push k x) = Series.rounds (n.eval z x) :=
    (h.h.term.eval_wk z (push k x)).trans (h.h.spec z x)
  have hs : h.pow.wk.eval z (push k x) = 2^h.h.term.wk.eval z (push k x) := by
    rw [hd, Expr.eval_wk]; exact h.spec z x
  rw [Expr.eval, eval_anchor _ _ _ _ _ hs, hd, Expr.eval_wk]
  rfl

#print axioms left
#print axioms right
#print axioms eval_row

end CCV.OutCursor.RouteRank
