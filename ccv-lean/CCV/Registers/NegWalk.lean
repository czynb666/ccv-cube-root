import CCV.Registers.NegDag
import CCV.Registers.Recipes

namespace CCV.Registers.Neg

open CCV.Sharing CCV.Replay

private def half : Stmt 9 := Recipes.div 4 5 (.reg 4) (.reg 1)

private def step : Stmt 9 := .seq half <|
  .seq (.branch (.reg 7) (.reg 4) .skip (.sub 7 (.reg 7) (.reg 4) false)) (.dec 4)

private def node : Query 9 := .pre half <| .pre (.dec 0) <|
  .pre (.sub 4 (.reg 0) (.reg 4) false) (.bin .nand 4 0)

/-- Track `slots remaining - 1` rather than the height itself. The leaf
    source is held in 8; no path stack or expression is supplied. -/
def seek : Query 9 := .pre (.loop (.reg 7) (.reg 4) step)
  (.branch .zero (.reg 4) node (.bin .and 8 8))

variable {n w v j h : Nat} {s : Bank 9}

private def cut (s : Bank 9) (v : Nat) := put (put s 5 0) 4 v

private theorem half_runs (h1 : s 1 = 2) (h4 : s 4 = v+v) (hw : v+v < 2^w) :
    Runs n w half s (cut s v) := by
  have r := Recipes.div_runs (s := s) (n := n) (w := w) 4 5 (.reg 4) (.reg 1)
    (by decide) (by intro e; cases e) (by intro e; cases e) (show s 4 < 2^w by omega)
  rw [Arg.val, Arg.val, h4, h1, show (v+v)/2 = v by omega] at r
  exact r

private theorem left (h1 : s 1 = 2) (h4 : s 4 = v+v) (hw : v+v < 2^w) (hj : s 7 < v) :
    Runs n w step s (put (cut s v) 4 (v-1)) :=
  .seq (half_runs h1 h4 hw) (.seq (.yes hj .skip) .sub)

private theorem right (h1 : s 1 = 2) (h4 : s 4 = v+v) (hw : v+v < 2^w) (hj : v ≤ s 7) :
    Runs n w step s (put (put (cut s v) 7 (s 7 - v)) 4 (v-1)) :=
  .seq (half_runs h1 h4 hw) (.seq (.no hj .sub) .sub)

private theorem node_gate (h1 : s 1 = 2) (h4 : s 4 = v+v) (hw : v+v < 2^w) :
    Yields n w node s (.bin .nand (s 0-1-v) (s 0-1)) :=
  .pre (half_runs h1 h4 hw) (.pre .sub (.pre .sub .bin))

theorem seek_yields (src : Bus) (a b : Nat) (hj : j < slots h) (hw : slots h < 2^w)
    (h0 : s 0 = b+j) (h1 : s 1 = 2) (h4 : s 4 = slots h - 1) (h7 : s 7 = j)
    (h8 : s 8 = src a) : Yields n w seek s (slot src h (nest h a) b j) := by
  induction h generalizing j b s with
  | zero =>
    change j < 1 at hj
    change s 4 = 0 at h4
    rw [show j = 0 by omega, nest, slot, padGate, ite_eq_left (show 0 = slots 0 - 1 from rfl), ← h8]
    exact .pre (.stop (show s 4 ≤ s 7 by omega)) (.no (show s 4 ≤ 0 by omega) .bin)
  | succ h ih =>
    rw [slots_step] at hw hj h4
    rw [Nat.add_sub_cancel] at h4
    have hp := slots_pos h
    have ht : slots h + slots h < 2^w := by omega
    rw [nest, slot, nodeGate]
    split
    · rename_i hl
      refine Yields.more (show s 7 < s 4 by omega) (left h1 h4 ht (by omega)) ?_
      exact ih b hl (by omega) h0 h1 rfl h7 h8
    split
    · rename_i hr
      refine Yields.more (show s 7 < s 4 by omega) (right h1 h4 ht (by omega)) ?_
      exact ih (b+slots h) (by omega) (by omega)
        (show s 0 = b + slots h + (j-slots h) by omega) h1 rfl
        (show s 7 - slots h = j - slots h by omega) h8
    · refine .pre (.stop (show s 4 ≤ s 7 by omega)) (.yes (show 0 < s 4 by omega) ?_)
      rw [show root b h = s 0 - 1 - slots h by unfold root; omega,
        show root (b+slots h) h = s 0 - 1 by unfold root; omega]
      exact node_gate h1 h4 ht

#print axioms seek_yields

end CCV.Registers.Neg
