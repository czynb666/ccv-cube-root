import CCV.TreeCursor.Frame
import CCV.TreeCursor.Fold

namespace CCV.TreeCursor.Patch
open Registers Replay Sharing IndexExpr

variable (p : Patch)

/-- The only leaf obligation is an equality of mathematical gates, even for
    the padding positions. The leaf can depend on the path's final offset. -/
def Leaves (n i : Nat) (src : Bus) (cut : Nat) (f : Nat → Words.Expr) : Prop :=
  ∀ off, off < p.len.eval n (arg i) → ∀ h b j, j < slots h →
    p.leaf.eval n (frame i 1 off (slots h) b j) =
      slot src h (Encoding.Circuit.clip cut (f off)) b j

/-- A pointwise interpretation into the original expression language.
    The bus, clipping threshold, family of leaves and height can all vary. -/
inductive Matches (n i : Nat) (g : Gate) : Prop where
  | direct (on : 0 < p.bypass.eval n (arg i)) (eq : p.direct.eval n (p.startFrame n i) = g)
  | tree {src : Bus} {cut h : Nat} {f : Nat → Words.Expr}
      (off : p.bypass.eval n (arg i) = 0) (cells : p.cells.eval n (arg i) = slots h)
      (pos : p.pos.eval n (arg i) < slots h) (leaves : p.Leaves n i src cut f)
      (eq : slot src h (Encoding.Circuit.clip cut (Fold.tree p.conj (p.len.eval n (arg i)) f))
        (p.base.eval n (arg i)) (p.pos.eval n (arg i)) = g)

variable {p} {src : Bus} {f : Nat → Words.Expr} {cut n i r m off h b j : Nat} {g : Gate}

theorem descend_correct (active : p.bypass.eval n (arg i) = 0) (leaf : p.Leaves n i src cut f)
    (hj : j < slots h) (span : off + m ≤ p.len.eval n (arg i))
    (small : i+m+off+slots h+b+j < (n+2)^r) :
    p.machine.Returns r n (Fold.get p.conj src cut f m off h b j) (frame i m off (slots h) b j) := by
  have on : ¬ 0 < p.bypass.eval n (arg i) := Nat.not_lt.mpr (Nat.le_of_eq active)
  induction h using Nat.strongRecOn generalizing m off b j with
  | ind h ih =>
    have fit := frame_bound small
    rcases show m = 0 ∨ m = 1 ∨ 1 < m by omega with rfl | rfl | hm
    · refine .done fit (by rw [test_eq, ite_eq_right on, ite_eq_right (by decide)]) ?_
      rw [emit_eq, ite_eq_right on, ite_eq_left (by decide), Fold.get_zero, padGate]
      by_cases last : j = slots h - 1
      · rw [ite_eq_right (by omega), ite_eq_left last]
      · rw [ite_eq_left (by omega), ite_eq_right last]
    · refine .done fit (by rw [test_eq, ite_eq_right on, ite_eq_right (by decide)]) ?_
      rw [emit_eq, ite_eq_right on, ite_eq_right (by decide), ite_eq_left (by decide), Fold.get_one]
      exact leaf off (by omega) h b j hj
    cases h with
    | zero =>
      refine .done fit ?_ ?_
      · rw [test_eq, ite_eq_right on, ite_eq_left hm, show slots 0 - 1 = 0 from rfl,
          ite_eq_right (Nat.not_lt_zero j)]
      · rw [emit_eq, ite_eq_right on, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (show slots 0 < 2 from Nat.lt_succ_self _), Fold.get_flat hm]
    | succ h =>
      have hs := slots_step h
      have hp := slots_pos h
      have half : slots (h+1) / 2 = slots h := by omega
      by_cases root : slots h + slots h ≤ j
      · refine .done fit ?_ ?_
        · rw [test_eq, ite_eq_right on, ite_eq_left hm, ite_eq_right (by omega)]
        · rw [emit_eq, ite_eq_right on, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), half, Fold.get_root hm root]
          rfl
      refine .more fit (by rw [test_eq, ite_eq_right on, ite_eq_left hm, ite_eq_left (by omega)]; decide) ?_
      rw [advance_eq, half]
      by_cases left : j < slots h
      · simp only [ite_eq_left left, Fold.get_left hm left]
        exact ih h (Nat.lt_succ_self _) left (by omega) (by omega)
      · rw [Fold.get_right hm (Nat.le_of_not_lt left) (Nat.lt_of_not_le root)]
        simp only [ite_eq_right left]
        exact ih h (Nat.lt_succ_self _) (by omega) (by omega) (by omega)

theorem Matches.returns (h : p.Matches n i g) (hi : i < (n+2)^r) :
    p.machine.Returns (p.radius r) n g (p.machine.initial n i) := by
  have small := p.bound hi
  rw [initial, startFrame]
  cases h with
  | direct on eq =>
    refine .done (frame_bound small) (by rw [test_eq, ite_eq_left on]) ?_
    rw [emit_eq, ite_eq_left on]
    exact eq
  | tree active cells pos leaf eq =>
    rw [← eq, ← Fold.get_start, cells]
    rw [cells] at small
    exact descend_correct active leaf pos (by omega) small

theorem matches_walk (active : p.bypass.eval n (arg i) = 0) (cells : p.cells.eval n (arg i) = slots h)
    (pos : p.pos.eval n (arg i) < slots h) (leaf : p.Leaves n i src cut f) :
    p.Matches n i (Cursor.walk (Cursor.view src) h
      (Encoding.Circuit.clip cut (Fold.tree p.conj (p.len.eval n (arg i)) f))
      (p.base.eval n (arg i)) (p.pos.eval n (arg i))) :=
  .tree active cells pos leaf (Cursor.walk_slot ..).symm

#print axioms descend_correct
#print axioms Matches.returns
#print axioms matches_walk

end CCV.TreeCursor.Patch
