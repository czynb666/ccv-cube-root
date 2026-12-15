import CCV.TreeCursor.FoldEq
import CCV.Sharing.Patch

namespace CCV.MuxCursor.Seek
open Sharing Replay TreeCursor

private theorem slot_node {src : Bus} {c : Bool} {f : Nat → Words.Expr}
    {m off k base q : Nat} (hm : 1 < m) :
    slot src (k+1) (Fold.tree c m (fun r => f (off+r))) base q =
      nodeGate k base (if c then .and else .or)
        (slot src k (Fold.tree c (m/2) (fun r => f (off+r))) base)
        (slot src k (Fold.tree c (m-m/2) (fun r => f (off+m/2+r))) (base+slots k)) q := by
  rw [Fold.tree_split c _ hm]
  simp only [← Nat.add_assoc]
  cases c <;> rfl

/-- A backward induction principle for a query into an unclipped fold. Only
    the singleton branch needs to interpret a member of the leaf family. -/
theorem descend {src : Bus} {c : Bool} {f : Nat → Words.Expr} {L h b j : Nat}
    (P : Nat → Nat → Nat → Nat → Nat → Gate → Prop) (hj : j < slots h)
    (step : ∀ m off cells base q k g, off + m ≤ L → cells = slots k → q < cells →
      cells + base + q ≤ slots h + b + j → 1 < m → q < cells - 1 →
      P (if q < cells/2 then m/2 else m-m/2) (if q < cells/2 then off else off+m/2)
        (cells/2) (if q < cells/2 then base else base+cells/2)
        (if q < cells/2 then q else q-cells/2) g → P m off cells base q g)
    (leaf : ∀ off cells base q k, off + 1 ≤ L → cells = slots k → q < cells →
      cells + base + q ≤ slots h + b + j →
      P 1 off cells base q (slot src k (f off) base q))
    (stop : ∀ m off cells base q k, off + m ≤ L → cells = slots k → q < cells →
      cells + base + q ≤ slots h + b + j → m ≠ 1 → ¬ (1 < m ∧ q < cells - 1) →
      P m off cells base q (if m < 1 then (if q < cells-1 then .lit false else .lit c) else
        if cells < 2 then .lit false else
          .bin (if c then .and else .or) (base+(cells/2-1)) (base+cells/2+(cells/2-1)))) :
    P L 0 (slots h) b j (slot src h (Fold.tree c L f) b j) := by
  have go : ∀ k m off base q, off + m ≤ L → q < slots k →
      slots k + base + q ≤ slots h + b + j →
      P m off (slots k) base q (slot src k (Fold.tree c m (fun r => f (off+r))) base q) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro m off base q span hq bound
      rcases show m = 0 ∨ m = 1 ∨ 1 < m by omega with rfl | rfl | hm
      · have done := stop 0 off _ base q k span rfl hq bound (by decide) (by omega)
        rw [ite_eq_left (by decide)] at done
        rw [Fold.tree_zero, slot, padGate]
        by_cases last : q = slots k - 1
        · rw [ite_eq_left last]
          rwa [ite_eq_right (by omega)] at done
        · rw [ite_eq_right last]
          rwa [ite_eq_left (by omega)] at done
      · rw [Fold.tree_one, Nat.add_zero]
        exact leaf off _ base q k span rfl hq bound
      cases k with
      | zero =>
        have small : slots 0 < 2 := by decide
        have done := stop m off _ base q 0 span rfl hq bound (by omega) (by omega)
        rw [ite_eq_right (by omega), ite_eq_left small] at done
        rw [Fold.tree_split c _ hm]
        cases c <;> exact done
      | succ k =>
        have hs := slots_step k
        have hp := slots_pos k
        have half : slots (k+1) / 2 = slots k := by omega
        rw [slot_node hm, nodeGate]
        by_cases last : slots k + slots k ≤ q
        · have done := stop m off _ base q (k+1) span rfl hq bound (by omega) (by omega)
          rw [ite_eq_right (by omega), ite_eq_right (by omega), half] at done
          rw [ite_eq_right (by omega), ite_eq_right (Nat.not_lt.mpr last)]
          exact done
        refine step m off _ base q (k+1) _ span rfl hq bound hm (by omega) ?_
        rw [half]
        by_cases left : q < slots k
        · simp only [ite_eq_left left]
          exact ih k (Nat.lt_succ_self _) _ _ _ _ (by omega) left (by omega)
        · simp only [ite_eq_right left, ite_eq_left (Nat.lt_of_not_le last)]
          exact ih k (Nat.lt_succ_self _) _ _ _ _ (by omega) (by omega) (by omega)
  simpa only [Nat.zero_add] using go h L 0 b j (by omega) hj (Nat.le_refl _)

#print axioms descend

end CCV.MuxCursor.Seek
