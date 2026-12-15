import CCV.EngineCursor.Literal
import CCV.EngineCursor.Matrix
import CCV.EngineCursor.Row
import CCV.EngineCursor.Geom
import CCV.EngineCursor.Fill

namespace CCV.EngineCursor
open BuildCursor StageCursor Literal

def evaluate (a : StageCursor.Alu) (B m : E) (p : Masks) (q : Cols) : Plan Cols :=
  chain (geom (matrix a literals) B m p q) fun s =>
  chain (fill literals (rows a literals) B m p s B) ((substitution a).subst B m)

theorem evaluate_models (a : StageCursor.Alu) {z i : Nat} (B m : E) {p P q Q}
    (hp : MasksOK z i p P) (hq : ColsOK z i q Q) :
    Models z i (ColsOK z i) (evaluate a B m p q) (SeriesDag.evalB (val z i B) (val z i m) P Q) := by
  unfold evaluate SeriesDag.evalB
  refine (geom_models (matrix a literals) B m hp hq).chain fun _ _ hs => ?_
  refine (table_models literals (rows a literals) B m hp hs).chain fun _ _ hc => ?_
  exact (substitution a).models B m hc

def engine (a : StageCursor.Alu) : StageCursor.Engine where
  eval := evaluate a
  models := evaluate_models a

#check (engine : StageCursor.Alu → StageCursor.Engine)
#print axioms evaluate_models
#print axioms engine

end CCV.EngineCursor
