import CCV.Sharing.Cursor

namespace CCV.MuxCursor.Source
open Replay Sharing

variable {P : Nat → Prop} {src : Bus} {g : Gate} {j b l r h : Nat} {op : Op}

private theorem leaf {e : Words.Expr} (hs : ∀ i, P (src i))
    (hv : Cursor.view src e = .leaf g) (he : padGate h g j = .bin op l r) : P l ∧ P r := by
  unfold padGate at he
  split at he
  · cases e <;> simp only [Cursor.view] at hv <;> cases hv <;> cases he
    exact ⟨hs _, hs _⟩
  · cases he

/-- Every predecessor is internal or on the source bus. This holds for
    arbitrary formulas and padding, including both copies under negation. -/
theorem parents {e : Words.Expr} (hs : ∀ i, P (src i)) (block : ∀ i, i < slots h → P (b+i))
    (he : slot src h e b j = .bin op l r) : P l ∧ P r := by
  rw [← Cursor.walk_slot] at he
  induction h generalizing e b j with
  | zero =>
    rw [Cursor.walk] at he
    cases hv : Cursor.view src e with
    | leaf g => rw [hv] at he; exact leaf hs hv he
    | fork => rw [hv] at he; cases he
  | succ h ih =>
    rw [Cursor.walk] at he
    cases hv : Cursor.view src e with
    | leaf g => rw [hv] at he; exact leaf hs hv he
    | fork a x y =>
      simp only [hv] at he
      have size := slots_step h
      have pos := slots_pos h
      by_cases left : j < slots h
      · rw [ite_eq_left left] at he
        exact ih (fun i hi => block i (by omega)) he
      rw [ite_eq_right left] at he
      by_cases right : j < slots h + slots h
      · rw [ite_eq_left right] at he
        apply ih _ he
        intro i hi
        rw [Nat.add_assoc]
        exact block _ (by omega)
      rw [ite_eq_right right] at he
      cases he
      refine ⟨block (slots h - 1) (by omega), ?_⟩
      rw [root, Nat.add_assoc]
      exact block _ (by omega)

#print axioms parents

end CCV.MuxCursor.Source
