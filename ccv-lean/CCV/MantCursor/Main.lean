import CCV.MantCursor.Align
import CCV.MantCursor.Pairs
import CCV.MantCursor.Route
import CCV.MantCursor.Advance
import CCV.MantCursor.Readout

namespace CCV.MantCursor
open BuildCursor StageCursor

/-- The table of ordered pairs is shared by every masked lookup. -/
def rates (a : Alu) (d : Divider) (m B j : E) (p : Masks) (s : State) : Plan Cols :=
  chain (shiftBank a m B j s) fun u =>
  chain (a.zero B) fun x =>
  chain (pairs a d m B j u) fun g =>
  routes a B m p x g

theorem rates_models (a : Alu) (d : Divider) {z i : Nat} (m B j : E) {p P s S}
    (hp : MasksOK z i p P) (hs : StateOK z i s S) :
    Models z i (ColsOK z i) (rates a d m B j p s)
      (SeriesDag.Dynamic.ratesB (val z i m) (val z i B) (val z i j) P S) := by
  unfold rates SeriesDag.Dynamic.ratesB
  refine (shiftBank_models a m B j hs).chain fun _ _ hu => ?_
  refine (a.zero_models B).chain fun _ _ hx => ?_
  refine (pairs_models a d m B j hu).chain fun _ _ hg => ?_
  exact routes_models a B m hp hx hg

def test (a : Alu) (m B j : E) (s : State) : Plan (E → E) :=
  chain (shiftBank a m B j s) (readPins a m (B+2*j) (B-1+j))

theorem test_models (a : Alu) {z i : Nat} (m B j : E) {s S} (hs : StateOK z i s S) :
    Models z i (Table z i (PinOK z i)) (test a m B j s)
      (Mantissa.testB (val z i m) (val z i B) (val z i j) S) := by
  dsimp only [test, Mantissa.testB]
  refine (shiftBank_models a m B j hs).chain fun _ _ hu => ?_
  exact readPins_models a m (B+2*j) (B-1+j) hu

def mant (a : Alu) (d : Divider) : Mant where
  rates := rates a d
  advance := advance a d
  test := test a
  rates_models := rates_models a d
  advance_models := advance_models a d
  test_models := test_models a

#check (mant : CCV.StageCursor.Alu → CCV.StageCursor.Divider → CCV.StageCursor.Mant)
#print axioms rates_models
#print axioms advance_models
#print axioms test_models
#print axioms mant

end CCV.MantCursor
