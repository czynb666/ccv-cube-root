import CCV.TreeCursor.FoldEq
import CCV.Encoding.Compile

namespace CCV.TreeCursor.Fold
open Sharing Replay Encoding.Circuit

/-- `off` indexes the original family of leaves, `b` the physical block. -/
def get (c : Bool) (src : Bus) (cut : Nat) (f : Nat → Words.Expr)
    (m off h b j : Nat) :=
  slot src h (clip cut (tree c m (fun r => f (off + r)))) b j

variable {c : Bool} {src : Bus} {cut : Nat} {f : Nat → Words.Expr} {m off h b j : Nat}

theorem get_start :
    get c src cut f m 0 h b j = slot src h (clip cut (tree c m f)) b j := by
  simp only [get, Nat.zero_add]

theorem get_zero : get c src cut f 0 off h b j = padGate h (.lit c) j := by
  rw [get, tree_zero, clip, slot]

theorem get_one : get c src cut f 1 off h b j = slot src h (clip cut (f off)) b j := by
  rw [get, tree_one, Nat.add_zero]

theorem get_flat (hm : 1 < m) : get c src cut f m off 0 b j = .lit false := by
  rw [get, tree_split c _ hm]
  cases c <;> rfl

theorem get_node (hm : 1 < m) :
    get c src cut f m off (h+1) b j = nodeGate h b (if c then .and else .or)
      (get c src cut f (m / 2) off h b)
      (get c src cut f (m - m / 2) (off + m / 2) h (b + slots h)) j := by
  rw [get, tree_split c _ hm]
  simp only [← Nat.add_assoc]
  cases c <;> rfl

theorem get_left (hm : 1 < m) (hj : j < slots h) :
    get c src cut f m off (h+1) b j = get c src cut f (m / 2) off h b j := by
  rw [get_node hm, nodeGate, ite_eq_left hj]

theorem get_right (hm : 1 < m) (hl : slots h ≤ j) (hj : j < slots h + slots h) :
    get c src cut f m off (h+1) b j =
      get c src cut f (m - m / 2) (off + m / 2) h (b + slots h) (j - slots h) := by
  rw [get_node hm, nodeGate, ite_eq_right (Nat.not_lt.mpr hl), ite_eq_left hj]

theorem get_root (hm : 1 < m) (hj : slots h + slots h ≤ j) :
    get c src cut f m off (h+1) b j =
      .bin (if c then .and else .or) (root b h) (root (b + slots h) h) := by
  rw [get_node hm, nodeGate, ite_eq_right (show ¬j < slots h by omega),
    ite_eq_right (Nat.not_lt.mpr hj)]

/-- Only the clipped leaves in the selected interval affect its physical gates. -/
theorem get_congr {g : Nat → Words.Expr} {cut' off' : Nat}
    (hf : ∀ i, i < m → clip cut (f (off + i)) = clip cut' (g (off' + i))) :
    get c src cut f m off h b j = get c src cut' g m off' h b j := by
  induction m using Nat.strongRecOn generalizing off off' h b j with
  | ind m ih =>
    rcases show m = 0 ∨ m = 1 ∨ 1 < m by omega with rfl | rfl | hm
    · rw [get_zero, get_zero]
    · have he := hf 0 (by decide)
      simp only [Nat.add_zero] at he
      rw [get_one, get_one, he]
    cases h with
    | zero => rw [get_flat hm, get_flat hm]
    | succ h =>
      by_cases hl : j < slots h
      · rw [get_left hm hl, get_left hm hl]
        exact ih _ (by omega) (fun i hi => hf i (by omega))
      by_cases hr : j < slots h + slots h
      · rw [get_right hm (Nat.le_of_not_lt hl) hr, get_right hm (Nat.le_of_not_lt hl) hr]
        apply ih _ (by omega)
        intro i hi
        simpa only [Nat.add_assoc] using hf (m / 2 + i) (by omega)
      rw [get_root hm (Nat.le_of_not_lt hr), get_root hm (Nat.le_of_not_lt hr)]

#print axioms get_start
#print axioms get_zero
#print axioms get_one
#print axioms get_flat
#print axioms get_node
#print axioms get_left
#print axioms get_right
#print axioms get_root
#print axioms get_congr

end CCV.TreeCursor.Fold
