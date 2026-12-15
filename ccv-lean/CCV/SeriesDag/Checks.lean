import CCV.SeriesDag.Tape
import CCV.SeriesDag.MatrixCheck
import CCV.SeriesDag.SourceCheck

namespace CCV.SeriesDag.Checks
open Sharing Series

/-- At four rows both parent fields are two bits. The final row is the
    inverse of row 2 or row 0; the mean has weight 3/4 or zero. -/
def sample (parent weight : Bool) : List Bool :=
  [false,false,false,false,false,false,
   false,true, false,false,false,false,
   true, true, false,false,true, false,
   true, false,false,parent,false,false,
   false,false, false,false, weight,weight, false,false]

theorem sample_topo (p q : Bool) : Topo 4 (readLayout 4 (inputEnv (sample p q))) := by
  intro i hi
  rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega with rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · exact (by decide : 0 < 2 ∧ 1 < 2)
  · cases p
    · exact (by decide : 0 < 3)
    · exact (by decide : 2 < 3)

def result (p q : Bool) := decode (outputScale 2 4)
  (signedAt (tapeDag 2 4) (sample p q) (width 2 4) (tapeOut 2 4 3))

private theorem read_sample (p q : Bool) : result p q = decode (outputScale 2 4)
    (ievaluate 2 4 (readLayout 4 (inputEnv (sample p q))) (readWeights 2 4 (inputEnv (sample p q))) 3) :=
  congrArg (decode (outputScale 2 4)) (tape_correct 2 (sample_topo p q) 3 (by decide)).2.1

/-- Three tapes, one graph, one fixed read address. -/
theorem varying_inputs : result true true = 15/16 ∧ result true false = 9/8 ∧
    result false true = 57/64 := by
  simp only [read_sample]
  decide +kernel

theorem zero_order : signedAt (tapeDag 0 1) [false,true] (width 0 1) (tapeOut 0 1 0) = 1 := by
  have ht : Topo 1 (readLayout 1 (inputEnv [false,true])) := by
    intro i hi
    rw [show i = 0 by omega]
    trivial
  exact (tape_correct 0 ht 0 (by decide)).2.1.trans (by decide +kernel)

#print axioms varying_inputs
#print axioms zero_order

end CCV.SeriesDag.Checks
