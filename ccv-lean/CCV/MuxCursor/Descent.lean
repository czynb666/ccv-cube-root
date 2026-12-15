import CCV.MuxCursor.Frame
import CCV.MuxCursor.Seek

namespace CCV.MuxCursor.Plan
open Registers Replay Sharing IndexExpr TreeCursor

/-- A semantic check of the three arithmetic expressions, not an argument
    to the register machine. The concrete instantiation uses `Dynamic.runB`. -/
structure Wired (a : Plan) (z p M : Nat) (src : Bus) : Prop where
  count : dim a.count z = M
  head : ∀ x : Bank 7, x 0 = p → a.head.eval z x = src 0
  addr : ∀ x : Bank 7, x 0 = p → x 3 < Series.rounds M → a.addr.eval z x = src (1 + x 3)
  data : ∀ x : Bank 7, x 0 = p → x 3 < M → a.data.eval z x = src (1 + Series.rounds M + x 3)

variable {a : Plan} {z p M t L h b j r d : Nat} {src : Bus} {c : Bool} {f : Nat → Words.Expr}

/-- Both descents use the very same loop and scratch space. The singleton
    case can stop or hand over to a new frame with a different reducer. -/
theorem fold (ht : 0 < t) (hc : decide (1 < t) = c) (hj : j < slots h)
    (small : p+t+L+slots h+b+j < (z+2)^r)
    (one : ∀ u k base q, u < L → q < slots k → slots k + base + q ≤ slots h + b + j →
      a.machine.Returns r z (slot src k (f u) base q) (frame p t 1 u (slots k) base q)) :
    a.machine.Returns r z (slot src h (Fold.tree c L f) b j) (frame p t L 0 (slots h) b j) := by
  let P := fun m off s base q g => a.machine.Returns r z g (frame p t m off s base q)
  refine Seek.descend (src := src) (c := c) (f := f) (L := L) (b := b) P hj ?_ ?_ ?_
  · intro m off s base q k g hm _ _ hs grow go next
    refine Loop.Returns.more (bound (by omega)) ?_ ?_
    · rw [test_eq, ite_eq_right (by omega), ite_eq_left grow, ite_eq_left go]
      exact Nat.zero_lt_one
    · rw [advance, ite_eq_right (by omega), ite_eq_left grow]
      exact next
  · rintro off _ base q k hl rfl hq hs
    exact one off k base q hl hq hs
  · intro m off s base q k hm _ _ hs ne halt
    refine Loop.Returns.done (bound (by omega)) ?_ ?_
    · rw [test_eq, ite_eq_right (by omega)]
      by_cases hi : 1 < m
      · rw [ite_eq_left hi, ite_eq_right (fun h => halt ⟨hi, h⟩)]
      · rw [ite_eq_right hi, ite_eq_left (by omega)]
    · rw [emit_eq _ _ _ _ _ _ _ _ ht]
      rw [hc]
      by_cases hl : m < 1
      · rw [ite_eq_left hl, ite_eq_left hl]
      · rw [ite_eq_right hl, ite_eq_right hl, ite_eq_right (by omega)]

theorem Wired.equal (w : a.Wired z p M src) (hd : d < M) (hj : j < slots h)
    (small : p+(d+2)+Series.rounds M+slots h+b+j < (z+2)^r) :
    a.machine.Returns r z (slot src h (Encoding.eqBits 1 (Series.rounds M) d) b j)
      (frame p (d+2) (Series.rounds M) 0 (slots h) b j) := by
  rw [Bit.eqBits_tree hd]
  refine fold (by omega) (decide_eq_true (by omega)) hj small ?_
  intro u k base q hu _ hs
  let x : Bank 7 := frame p (d+2) 1 u (slots k) base q
  refine .done (bound (by omega)) ?_ ?_
  · rw [test_eq, ite_eq_right (by omega), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by omega)]
  · rw [emit_eq _ _ _ _ _ _ _ _ (show 0 < d+2 by omega)]
    rw [ite_eq_right (by decide), ite_eq_left (by decide), decide_eq_true (by omega)]
    have hpin : a.addr.eval z x = src (1 + (Expr.var 3).eval z x) := w.addr x rfl hu
    have track := Bit.tracks_code (v := 7) (Expr.var 1 - 2) (.var 3) a.addr (src := src)
      (x := x) (z := z) hpin
    have he := track (.var 4) (.var 5) (.var 6) (h := k) rfl
    change _ = slot src k (Bit.check (d+2-2) u) base q at he
    rw [Nat.add_sub_cancel] at he
    exact he

#print axioms fold
#print axioms Wired.equal

end CCV.MuxCursor.Plan
