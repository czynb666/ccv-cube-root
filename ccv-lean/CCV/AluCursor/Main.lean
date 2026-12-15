import CCV.AluCursor.Compare
import CCV.AluCursor.Dot
import CCV.AluCursor.Sum

namespace CCV.AluCursor

/-- Symbolic plans for the actual arithmetic builders. A binary operation's
    first input is the padded carry capacity, not the tree height. -/
def alu : StageCursor.Alu where
  unit := BuildCursor.unit
  zero := BuildCursor.zero
  choose := BuildCursor.choose
  low := BuildCursor.low
  drop := BuildCursor.drop
  push := BuildCursor.pushWord
  add := BuildCursor.add
  sub := BuildCursor.sub
  ule := BuildCursor.ule
  ult := ult
  times := BuildCursor.times
  zsum := BuildCursor.zsum
  zdot := BuildCursor.zdot
  unit_models := fun {z i} => BuildCursor.unit_models z i
  zero_models := fun {z i} => BuildCursor.zero_models z i
  choose_models := fun {_ _} w c {_ _ _ _} hx hy => BuildCursor.choose_models w c hx hy
  low_models := low_spec
  drop_models := drop_spec
  push_models := push_spec
  add_models := fun {_ _ _ _} w {_ _ _ _} hp hx hy => BuildCursor.add_models w hp hx hy
  sub_models := fun {_ _ _ _} w {_ _ _ _} hp hx hy => BuildCursor.sub_models w hp hx hy
  ule_models := ule_spec
  ult_models := ult_models
  times_models := times_spec
  zsum_models := fun {_ _} W n {_ _} hx => BuildCursor.zsum_models W n hx
  zdot_models := fun {_ _} W n {_ _ _ _} hx hy => BuildCursor.zdot_models W n hx hy

#check (alu : StageCursor.Alu)
#print axioms alu

end CCV.AluCursor
