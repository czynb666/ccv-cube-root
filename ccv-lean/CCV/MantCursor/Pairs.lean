import CCV.StageCursor.Operators

namespace CCV.MantCursor
open BuildCursor StageCursor IndexExpr

/-- The padded first input is shared by the numerator and denominator. -/
def theta (a : Alu) (d : Divider) (w B : E) (x y : Wire) : Plan Wire :=
  let W := w + B + 1
  let H := Level.bits (.ofExpr W)
  chain (a.low W w x) fun p =>
  chain (a.low W w y) fun q =>
  chain (a.push W B p) fun num =>
  chain (a.add H.pow W p q) fun den =>
  d.divide W num den

theorem theta_models (a : Alu) (d : Divider) {z i : Nat} (w B : E) {x X y Y}
    (hx : BusOK z i x X) (hy : BusOK z i y Y) :
    Models z i (BusOK z i) (theta a d w B x y) (Mantissa.thetaB (val z i w) (val z i B) X Y) := by
  let W := w + B + 1
  let H := Level.bits (.ofExpr W)
  have hh : val z i H.pow = 2 ^ Words.Bits.rounds (val z i W) := H.spec z (arg i)
  dsimp only [theta, Mantissa.thetaB]
  refine (a.low_models W w hx).chain fun _ _ hp => ?_
  refine (a.low_models W w hy).chain fun _ _ hq => ?_
  refine (a.push_models W B hp).chain fun _ _ hn => ?_
  refine (a.add_models W hh hp hq).chain fun _ _ hd => ?_
  exact d.models W hn hd

def pairs (a : Alu) (d : Divider) (m B j : E) (u : Cols) : Plan Grid :=
  let w := B + 2*j
  let n := (Sizes.theta (.ofExpr w) (.ofExpr B)).term
  tabulate m (m*n) fun r =>
  tabulate m n fun c => theta a d w B (u r) (u c)

theorem pairs_models (a : Alu) (d : Divider) {z i : Nat} (m B j : E) {u U}
    (hu : ColsOK z i u U) :
    Models z i (GridOK z i) (pairs a d m B j u)
      (SeriesDag.Dynamic.pairsB (val z i m) (val z i B) (val z i j) U) := by
  let w := B + 2*j
  let cost := Sizes.theta (.ofExpr w) (.ofExpr B)
  have hn : val z i cost.term =
      Mantissa.thetaN (Mantissa.alignWidth (val z i B) (val z i j)) (val z i B) :=
    cost.spec z (arg i)
  dsimp only [pairs, SeriesDag.Dynamic.pairsB]
  generalize cost.term = n at hn ⊢
  rw [← hn]
  refine tabulate_models (k := m) (n := m*n) (fun r => ?_) (fun _ _ _ => rfl)
  refine tabulate_models (k := m) (n := n) (fun c => theta_models a d w B (hu r) (hu c)) ?_
  intro c _ b
  rw [Mantissa.thetaB_size, hn]

#print axioms theta_models
#print axioms pairs_models

end CCV.MantCursor
