import CCV.MuxCursor.Descent

namespace CCV.MuxCursor.Plan
open Registers Replay Sharing IndexExpr TreeCursor SeriesDag.Encoded

def term (M d : Nat) : Words.Expr :=
  .and (Encoding.eqBits 1 (Series.rounds M) d) (.var (1+Series.rounds M+d))

variable {a : Plan} {z p M h b j r d : Nat} {src : Bus}

theorem Wired.term_emit (w : a.Wired z p M src) (hd : d < M) (s b j : Nat) :
    a.machine.emit.eval z (frame p 1 1 d s b j) =
      if s < 2 then .lit false else if j < s-1 then
        (if j < s-2 then .lit false else
          .bin .and (src (1+Series.rounds M+d)) (src (1+Series.rounds M+d)))
      else .bin .and (b+(s/2-1)) (b+s/2+(s/2-1)) := by
  let x : Bank 7 := frame p 1 1 d s b j
  change (edge a.data (.var 4 - 2)).eval z x = _
  have e := edge_eq a.data (.var 4 - 2) z p 1 1 d s b j
  have hp := w.data x rfl hd
  rw [e, hp]
  rfl

theorem Wired.term_query (w : a.Wired z p M src) (hd : d < M) (hj : j < slots h)
    (small : p+2+d+Series.rounds M+slots h+b+j < (z+2)^r) :
    a.machine.Returns r z (slot src h (term M d) b j) (frame p 1 1 d (slots h) b j) := by
  have fit := bound (show p+1+1+d+slots h+b+j < (z+2)^r by omega)
  cases h with
  | zero =>
    refine .done fit ?_ ?_
    · rw [test_eq, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left (by decide), show slots 0 / 2 = 0 by decide, ite_eq_right (Nat.not_lt_zero j)]
    · rw [w.term_emit hd, ite_eq_left (show slots 0 < 2 by decide)]; rfl
  | succ h =>
    have step := slots_step h
    have pos := slots_pos h
    have half : slots (h+1)/2 = slots h := by omega
    have ht : a.machine.test.eval z (frame p 1 1 d (slots (h+1)) b j) =
        if j < slots h then 1 else 0 := by
      change (if j < slots (h+1)/2 then 1 else 0) = _
      rw [half]
    rw [term, slot, nodeGate]
    by_cases left : j < slots h
    · rw [ite_eq_left left]
      refine .more fit (by rw [ht, ite_eq_left left]; decide) ?_
      rw [advance, ite_eq_right (by decide), ite_eq_right (by decide), w.count, half]
      exact w.equal hd left (by omega)
    rw [ite_eq_right left]
    refine .done fit (ht.trans (ite_eq_right left)) ?_
    rw [w.term_emit hd, ite_eq_right (by omega), half]
    by_cases right : j < slots h + slots h
    · rw [ite_eq_left right, ite_eq_left (by omega), slot, padGate]
      by_cases last : j - slots h = slots h - 1
      · rw [ite_eq_left last, ite_eq_right (by omega)]
      · rw [ite_eq_right last, ite_eq_left (by omega)]
    · rw [ite_eq_right right, ite_eq_right (by omega)]; rfl

theorem Wired.any (w : a.Wired z p M src) (hj : j < slots h)
    (small : p+2+M+Series.rounds M+slots h+b+j < (z+2)^r) :
    a.machine.Returns r z (slot src h (Encoding.anyTree M (term M)) b j)
      (frame p 1 M 0 (slots h) b j) := by
  refine fold (src := src) (f := term M) (c := false) Nat.zero_lt_one rfl hj (by omega) ?_
  intro d k base q hd hq hs
  exact w.term_query hd hq (by omega)

theorem Wired.head_emit (w : a.Wired z p M src) (s b j : Nat) :
    a.machine.emit.eval z (frame p 0 M 0 s b j) =
      if s < 2 then .lit false else if j < s-1 then
        (if j < s/2-1 then .lit false else .bin .and (src 0) (src 0))
      else .bin .and (b+(s/2-1)) (b+s/2+(s/2-1)) := by
  let x : Bank 7 := frame p 0 M 0 s b j
  change (edge a.head (.var 4 / 2 - 1)).eval z x = _
  rw [edge_eq, w.head x rfl]
  rfl

/-- Includes both variable copies of a negative test, all padding and
    all merge gates. No assumption on the height of a queried slot. -/
theorem Wired.slot (w : a.Wired z p M src) (hj : j < slots h)
    (small : p+2+M+Series.rounds M+slots h+b+j < (z+2)^r) :
    a.machine.Returns r z (Sharing.slot src h (muxExpr M) b j)
      (frame p 0 M 0 (slots h) b j) := by
  have fit := bound (show p+0+M+0+slots h+b+j < (z+2)^r by omega)
  cases h with
  | zero =>
    refine .done fit ?_ ?_
    · rw [test_eq, ite_eq_left (by decide), ite_eq_right (show ¬j < slots 0 / 2 from Nat.not_lt_zero _),
        ite_eq_right (show ¬ j < slots 0 - 1 from Nat.not_lt_zero _)]
    · rw [w.head_emit, ite_eq_left (show slots 0 < 2 by decide)]; rfl
  | succ h =>
    have step := slots_step h
    have pos := slots_pos h
    have half : slots (h+1)/2 = slots h := by omega
    have ht := test_eq a z p 0 M 0 (slots (h+1)) b j
    rw [ite_eq_left (by decide), half] at ht
    rw [muxExpr, Sharing.slot, nodeGate]
    by_cases left : j < slots h
    · rw [ite_eq_left left, Sharing.slot, padGate]
      refine .done fit (ht.trans (ite_eq_left left)) ?_
      rw [w.head_emit, ite_eq_right (by omega), ite_eq_left (by omega), half]
      by_cases last : j = slots h - 1
      · rw [ite_eq_left last, ite_eq_right (by omega)]
      · rw [ite_eq_right last, ite_eq_left (by omega)]
    rw [ite_eq_right left]
    rw [ite_eq_right left] at ht
    by_cases right : j < slots h + slots h
    · rw [ite_eq_left right]
      refine .more fit (by rw [ht, ite_eq_left (by omega)]; decide) ?_
      rw [advance, ite_eq_left (by decide), half]
      exact w.any (by omega) (by omega)
    · rw [ite_eq_right right]
      refine .done fit (ht.trans (ite_eq_right (by omega))) ?_
      rw [w.head_emit, ite_eq_right (by omega), ite_eq_right (by omega), half]
      rfl

#print axioms Wired.term_query
#print axioms Wired.any
#print axioms Wired.slot

end CCV.MuxCursor.Plan
