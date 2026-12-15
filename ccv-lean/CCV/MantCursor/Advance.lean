import CCV.MantCursor.Quotient
import CCV.MantCursor.Normalize

namespace CCV.MantCursor
open BuildCursor StageCursor IndexExpr

/-- The mantissa and exponent arms read the same quotient, in that order. -/
def update (a : Alu) (d : Divider) (B W j : E) (n x y k : Wire) : Plan (Wire × Wire) :=
  chain zeroPin fun r =>
  chain (updateQuot a d B W r n x y) fun q =>
  together (updateMant a B q) (updateExp a B j r q k)

theorem update_models (a : Alu) (d : Divider) {z i : Nat} (B W j : E) {n N x X y Y k K}
    (hn : BusOK z i n N) (hx : BusOK z i x X) (hy : BusOK z i y Y) (hk : BusOK z i k K) :
    Models z i (Both (BusOK z i) (BusOK z i)) (update a d B W j n x y k)
      (Mantissa.updateB (val z i B) (val z i W) (val z i j) N X Y K) := by
  unfold update Mantissa.updateB
  refine zeroPin_models.chain ?_
  intro r R hr
  change val z i r = R at hr
  subst R
  refine (updateQuot_models a d B W r hn hx hy).chain ?_
  intro q Q hq
  exact (updateMant_models a B hq).together (updateExp_models a B j r hq hk)

/-- Allocate the common denominator once, before the parallel lanes. -/
def advance (a : Alu) (d : Divider) (m B j : E) (s : State) (u : Cols) : Plan State :=
  let e := B*3 + B*B*m
  let W := e+1
  let n := (Sizes.update (.ofExpr B) (.ofExpr W) (.ofExpr j)).term
  chain (a.unit W e) fun y =>
  tabulate m n fun t => update a d B W j (s t).1 (u t) y (s t).2

theorem advance_models (a : Alu) (d : Divider) {z i : Nat} (m B j : E) {s S u U}
    (hs : StateOK z i s S) (hu : ColsOK z i u U) :
    Models z i (StateOK z i) (advance a d m B j s u)
      (Mantissa.advanceB (val z i m) (val z i B) (val z i j) S U) := by
  let e := B*3 + B*B*m
  let W := e+1
  let cost := Sizes.update (.ofExpr B) (.ofExpr W) (.ofExpr j)
  have hn : val z i cost.term = Mantissa.updateN (val z i B)
      (Mantissa.factorWidth (val z i B) (val z i m)) (val z i j) := cost.spec z (arg i)
  dsimp only [advance, Mantissa.advanceB]
  refine (a.unit_models W e).chain ?_
  intro y Y hy
  rw [← hn]
  refine tabulate_models (fun t => update_models a d B W j (hs t).1 (hu t) hy (hs t).2) ?_
  intro t _ b
  rw [Mantissa.updateB_size, hn]

#print axioms update_models
#print axioms advance_models

end CCV.MantCursor
