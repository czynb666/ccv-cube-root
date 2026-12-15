import CCV.StageCursor.Graph
import CCV.RowCursor.Original
import CCV.AluCursor.Main
import CCV.DivCursor.Main
import CCV.EngineCursor.Main
import CCV.MantCursor.Main

namespace CCV.StageCursor
open IndexExpr

def program (S : Shape) : MuxCursor.Code :=
  let a := AluCursor.alu
  Graph.program S a (MantCursor.mant a (DivCursor.divider a)) (EngineCursor.engine a) (RowCursor.program S)

theorem front_spec (S : Shape) (z : Nat) : Graph.FrontSpec S (RowCursor.program S) z :=
  fun _ hi => RowCursor.spec (S := S) (z := z) hi

theorem all_gates (S : Shape) (z i : Nat) (hi : i < (S.family z).size) :
    (program S).Spec z i ((S.family z).gate i) :=
  Graph.spec AluCursor.alu (MantCursor.mant AluCursor.alu (DivCursor.divider AluCursor.alu))
    (EngineCursor.engine AluCursor.alu) (front_spec S z) hi

/-- This is the original, unlayered DAG. The same control is used before,
    inside and after the stage iteration; the query never reads data bits. -/
theorem uniform (S : Shape) :
    let a := program S
    Replay.LogUniform a.gen S.family a.exponent a.budget :=
  Graph.uniform AluCursor.alu (MantCursor.mant AluCursor.alu (DivCursor.divider AluCursor.alu))
    (EngineCursor.engine AluCursor.alu) (front_spec S)

#print axioms program
#print axioms all_gates
#print axioms uniform

end CCV.StageCursor
